/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepRecover
public import GsqgSingular.WeightedStepSliceApply

@[expose] public section

/-!
# Recovery from physical measurements on a single period

For Hermitian sources the real part of the response on one period
and on the closed vertical bands determines all retained source modes.
This also applies when the two solutions have been extended to a
longer common interval.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

namespace GsqgSingular.WeightedStep

open Set MeasureTheory Propagator Hyperplane Horizontal.VerticalJet
open Horizontal (Weights value)
open Horizontal.Capped (Grid Space coeff)
open Band (Scales density)
open scoped ENNReal

variable {α ε R s u δ L f D : ℝ} {φ : ℝ → ℝ} {M : ℕ}
    (w : StripProfile α ε φ)

include w in
theorem jet_eq_of_value {x y : Jet (domain ε) M}
    (he : EqOn (value 0 x) (value 0 y) (domain ε)) : x = y := by
  apply w.embed_injective M
  apply Lp.ext
  filter_upwards [w.ae_domain,w.embed_ae x,w.embed_ae y] with z hz hx hy
  exact hx.trans ((he hz).trans hy.symm)

include w in
theorem CutAt.eq_of_real {G : Grid} {K K' : ℝ} {A B : ℤ → Jet (domain ε) M}
    (h : CutAt G K A) (h' : CutAt G K' B)
    (ha : ∀ j, A (-j) = barJet (A j)) (hb : ∀ j, B (-j) = barJet (B j))
    (he : ∀ x ∈ G.cell, ∀ y ∈ domain ε, (slice G A x y).re = (slice G B x y).re) :
    A = B := by
  funext j
  apply jet_eq_of_value w
  intro y hy
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr G.period_pos.ne')
  rw [← h.invert,← h'.invert]
  apply setIntegral_congr_fun (show MeasurableSet G.cell from measurableSet_Icc)
  intro x hx
  dsimp only
  rw [← slice_real G ha x y,← slice_real G hb x y,he x hx y hy]

/-- The physical, real-valued profile determined by a lattice path. -/
def physical {G : Grid} {H : ℝ≥0∞} {W : Weights (Icc u (0:ℝ))}
    (X : Space G H W (domain ε) M) (t : Icc u 0) (x y : ℝ) : ℝ :=
  (slice G (atClock (coeff X) t) x y).re

theorem physical_zero (G : Grid) (H : ℝ≥0∞) (W : Weights (Icc u (0:ℝ)))
    (t : Icc u 0) (x y : ℝ) :
    physical (0 : Space G H W (domain ε) M) t x y = 0 := by
  simp [physical,slice,atClock,coeff,value,rep_zero]

variable [IsProbabilityMeasure (density φ)]
    {w} {σ : Scales (α-1) R ε}
    {S : Schedule s 0 δ} {U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)}
    {Y : ℝ → Graph (density φ)} {F : Family ε M s}
    (h : SelectedAt w σ S U Y L f D F) (hs : s < 0)
    (G : Grid) (K : ℝ) (J H : ℝ≥0∞)
    (V : Weights (Icc s (0:ℝ))) (W : Weights (Icc u (0:ℝ)))

theorem SelectedAt.physical_eq_iff (hu : u ≤ s) (hf : ∀ t ∈ Icc s 0, 0 < S.lam t)
    (N N' : Space G J V (domain ε) M)
    (hn : ∀ j, coeff N (-j) = barPath (coeff N j))
    (hn' : ∀ j, coeff N' (-j) = barPath (coeff N' j)) :
    (∀ t, ∀ x ∈ G.cell, ∀ y ∈ domain ε,
      physical (h.gridCLM hs.le G K J H V W N) t x y =
      physical (h.gridCLM hs.le G K J H V W N') t x y) ↔
    ∀ j ∈ labels G K, coeff N j = coeff N' j := by
  rw [← h.grid_eq_iff hs G K J H V W hu hf N N']
  constructor
  · intro he
    have hr (Z : Space G J V (domain ε) M)
        (hz : ∀ j, coeff Z (-j) = barPath (coeff Z j)) (t : Icc u 0) (j : ℤ) :
        atClock (latticePath G K F (coeff Z) u) t (-j) =
          barJet (atClock (latticePath G K F (coeff Z) u) t j) := by
      rw [atClock,atClock,lattice_real G K F (coeff Z) h.2.2.1 hz,barPath_apply]
    have hc (Z : Space G J V (domain ε) M) :
        coeff (h.gridCLM hs.le G K J H V W Z) = latticePath G K F (coeff Z) u :=
      funext (h.gridCLM_coeff hs.le G K J H V W Z)
    unfold physical at he
    rw [hc,hc] at he
    refine Horizontal.Capped.ext fun j => ContinuousMap.ext fun t => ?_
    rw [h.gridCLM_coeff,h.gridCLM_coeff]
    exact congrFun (CutAt.eq_of_real w (lattice_cut G K F (coeff N) u t)
      (lattice_cut G K F (coeff N') u t) (hr N hn t) (hr N' hn' t) (he t)) j
  · intro he
    rw [he]
    exact fun _ _ _ _ _ => rfl

end GsqgSingular.WeightedStep
