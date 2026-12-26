/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepGrid
public import GsqgSingular.WeightedStepProbe

@[expose] public section

/-!
# Exact kernel of the lattice solution operator

Taking the derivative on the closed time interval recovers each retained
potential. The constant mode and frequencies outside the truncation are
therefore exactly the omitted data. In particular, as soon as one grid
frequency fits, the operator is nonzero.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000

namespace GsqgSingular.WeightedStep

open Set MeasureTheory Propagator Hyperplane Horizontal.VerticalJet
open Propagator.StripProfile (jetForcing)
open Band (Scales density)
open Horizontal (Weights)
open Horizontal.Capped (Grid Space coeff place coeff_place)
open scoped ENNReal

variable {α ε R s u δ k L f D : ℝ} {φ : ℝ → ℝ} {M : ℕ}
    {w : StripProfile α ε φ} {σ : Scales (α-1) R ε}
    {S : Schedule s 0 δ}

theorem IsResponse.recover {N N' X X' : Course ε M s}
    (h : IsResponse w S k N X) (h' : IsResponse w S k N' X')
    (hs : s < 0) (hk : k ≠ 0) (hf : ∀ t ∈ Icc s 0, 0 < S.lam t) (he : X = X') :
    N = N' := by
  subst X'
  refine ContinuousMap.ext fun t => ?_
  have hu := uniqueDiffOn_Icc hs _ t.property
  have hd := add_left_cancel (((h t t.property).derivWithin hu).symm.trans
    ((h' t t.property).derivWithin hu))
  rw [jetForcing,jetForcing,extend_on _ t.property,extend_on _ t.property] at hd
  by_contra hn
  exact smul_ne_zero (mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr (mul_ne_zero (hf t t.property).ne' hk)))
      (sub_ne_zero.mpr hn) (by rw [smul_sub,hd,sub_self])

theorem labels_nonempty_iff (G : Grid) (K : ℝ) :
    (labels G K).Nonempty ↔ 1/(G.N:ℝ) ≤ K := by
  have hG : 0 < (G.N:ℝ) := by exact_mod_cast G.positive
  constructor
  · rintro ⟨j,hj⟩
    have ha : 1 ≤ |(j:ℝ)| := by exact_mod_cast Int.one_le_abs hj.1
    refine le_trans ?_ hj.2
    rw [Grid.freq,abs_div,abs_of_pos hG]
    exact div_le_div_of_nonneg_right ha hG.le
  · intro h
    refine ⟨1,one_ne_zero,?_⟩
    rw [Grid.freq,Int.cast_one,abs_of_pos (one_div_pos.mpr hG)]
    exact h

variable [IsProbabilityMeasure (density φ)]
    {U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)}
    {Y : ℝ → Graph (density φ)} {F : Family ε M s}
    (h : SelectedAt w σ S U Y L f D F) (hs : s < 0)
    (G : Grid) (K : ℝ) (J H : ℝ≥0∞)
    (V : Weights (Icc s (0:ℝ))) (W : Weights (Icc u (0:ℝ)))

theorem SelectedAt.grid_eq_iff (hu : u ≤ s) (hf : ∀ t ∈ Icc s 0, 0 < S.lam t)
    (N N' : Space G J V (domain ε) M) :
    h.gridCLM hs.le G K J H V W N = h.gridCLM hs.le G K J H V W N' ↔
      ∀ j ∈ labels G K, coeff N j = coeff N' j := by
  constructor
  · intro he j hj
    have hx : shrink hu (coeff (h.gridCLM hs.le G K J H V W N) j) =
        shrink hu (coeff (h.gridCLM hs.le G K J H V W N') j) :=
      congrArg (fun X : Space G H W (domain ε) M => shrink hu (coeff X j)) he
    rw [h.gridCLM_coeff,h.gridCLM_coeff,lattice_in _ _ _ _ hj,lattice_in _ _ _ _ hj,
      shrink_common,shrink_common] at hx
    exact (h.1 _ _).recover (h.1 _ _) hs (label_freq hj) hf hx
  · intro hn
    refine Horizontal.Capped.ext fun j => ?_
    rw [h.gridCLM_coeff,h.gridCLM_coeff]
    by_cases hj : j ∈ labels G K
    · rw [lattice_in _ _ _ _ hj,lattice_in _ _ _ _ hj,hn j hj]
    · rw [lattice_out _ _ _ _ hj,lattice_out _ _ _ _ hj]

theorem SelectedAt.grid_ne_zero_iff (hu : u ≤ s) (hf : ∀ t ∈ Icc s 0, 0 < S.lam t) :
    h.gridCLM hs.le G K J H V W ≠ 0 ↔ 1/(G.N:ℝ) ≤ K := by
  rw [← labels_nonempty_iff]
  constructor
  · intro hn
    by_contra hnone
    apply hn
    refine ContinuousLinearMap.ext fun N => ?_
    have he := (h.grid_eq_iff hs G K J H V W hu hf N 0).mpr fun j hj =>
      False.elim (hnone ⟨j,hj⟩)
    rw [map_zero] at he
    exact he
  · rintro ⟨j,hj⟩ he
    have hq := (h.grid_eq_iff hs G K J H V W hu hf (place G J V j (probe w M s)) 0).mp
      (by simp only [he]; rfl) j hj
    rw [coeff_place,ite_eq_left rfl] at hq
    rw [coeff,map_zero] at hq
    exact probe_nonzero w M hs.le (by rw [hq,extend_zero]; rfl)

end GsqgSingular.WeightedStep
