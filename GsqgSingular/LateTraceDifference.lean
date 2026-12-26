/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateTraceResponse

@[expose] public section

/-!
# Stability of arbitrary derivatives in the initial data of a fixed selector

The primitive divides by the Fourier symbol only after projection.
At zero frequency both starts vanish. The small-frequency cancellation
is therefore unchanged in the difference estimate.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
open Set MeasureTheory
open scoped ENNReal ContDiff
namespace GsqgSingular.LateProfile.Initial
open Horizontal Horizontal.VerticalJet Horizontal.Capped Propagator
open GraphLevel GraphLevel.ErrorMode

open Filter LateGraph StripTimes Hyperplane WeightedStep
open GsqgSingular.LateProfile.Lattice (field_eq field_sub)
open Band (Scales density)
open Moving (startAt divide)

variable {α ε R E Q C l K : ℝ} {φ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]
    {w : StripProfile α ε φ} {σ : Scales (α-1) R ε}
    {m b c n : ℕ} {D : Motion (nextScale l) E}
    {U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)}
    {Y : ℝ → Graph (density φ)} {F : WeightedStep.Family ε m D.s}
    {G : Grid} {hm : 0 < m} {hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q}
    {p : D.Solver w σ m b c C U Y F}

theorem picked_diff (p : D.Solver w σ m b c C U Y F) (hm : 0 < m)
    (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q) (hK : 0 ≤ K)
    (N N' : (D.clock α b c).Paths G K (domain ε) m) (j : ℤ) :
    coeff (p.pickGraph hm hp hK (N-N')) j = coeff (p.pickGraph hm hp hK N) j -
      coeff (p.pickGraph hm hp hK N') j := by
  rw [p.pick_coeff,p.pick_coeff,p.pick_coeff]
  by_cases hj : j ∈ labels G K
  · rw [projected_in _ _ _ _ hj,projected_in _ _ _ _ hj,projected_in _ _ _ _ hj]
    have hs := Capped.coeff_sub N N' j
    have hd := p.difference (G.freq j) (coeff N j) (coeff N' j)
    exact (congrArg (F (G.freq j)) hs).trans hd
  rw [projected_out _ _ _ _ hj,projected_out _ _ _ _ hj,projected_out _ _ _ _ hj]
  exact (sub_zero (0 : Course ε m D.s)).symm

theorem picked_start_diff (p : D.Solver w σ m b c C U Y F) (hm : 0 < m)
    (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q) (hK : 0 ≤ K)
    (N N' : (D.clock α b c).Paths G K (domain ε) m) (j : ℤ) :
    startAt (p.pick hm hp hK (N-N')) j = startAt (p.pick hm hp hK N) j -
      startAt (p.pick hm hp hK N') j := by
  have hr (M : (D.clock α b c).Paths G K (domain ε) m) :=
    (p.picked hm hp hK M).initial_eq j
  rw [hr,hr,hr]
  unfold divide startAt
  rw [picked_diff,sub_apply,smul_sub]

theorem lift_diff {P : Moving} {B : ℝ} {X Y Z : P.Paths G K (domain ε) m}
    (hx : Estimates.Bounded (Estimates.domain ε) n B (field X P.left))
    (he : ∀ j, startAt X j = startAt Y j - startAt Z j) :
    Estimates.Bounded (Estimates.domain ε) n B (field Y P.left - field Z P.left) := by
  have h (j : ℤ) (y : domain ε) :
      value 0 (coeff (Y-Z) j P.left) y = value 0 (coeff X j P.left) y := by
    rw [Capped.coeff_sub,sub_apply]
    exact congrArg (fun v => value 0 v y) (he j).symm
  apply hx.congr
  rintro ⟨x,y⟩ hy
  have hd : y ∈ domain ε := bands_eq_domain ε ▸ (show y ∈ bands ε from hy.2)
  rw [Pi.sub_apply,← field_sub,field_eq,field_eq]
  exact congrArg Complex.re (same_value h x ⟨y,hd⟩)

theorem Ordered.difference {a : ℕ → ℝ} (h : Ordered p hm hp a)
    (hK : 0 ≤ K) (N N' : (D.clock α b c).Paths G K (domain ε) m) (n : ℕ) :
    let P := D.clock α b c
    let B := q l^(a n) * P.re * P.Y (observation w σ m) (N-N')
    Estimates.Bounded (Estimates.domain ε) n B
      (field (p.pick hm hp hK N) P.left - field (p.pick hm hp hK N') P.left) ∧
    Estimates.Bounded (Estimates.domain ε) n B
      (field (p.pickGraph hm hp hK N) P.left - field (p.pickGraph hm hp hK N') P.left) := by
  intro P B
  obtain ⟨hv,hx⟩ := h hK (N-N') n
  refine ⟨lift_diff hv (picked_start_diff p hm hp hK N N'),lift_diff hx ?_⟩
  intro j
  unfold startAt
  rw [picked_diff,sub_apply]

theorem Ordered.smooth {a : ℕ → ℝ} (h : Ordered p hm hp a)
    (hK : 0 ≤ K) (N : (D.clock α b c).Paths G K (domain ε) m) :
    let P := D.clock α b c
    ContDiffOn ℝ ∞ (field (p.pick hm hp hK N) P.left) (Estimates.domain ε) ∧
      ContDiffOn ℝ ∞ (field (p.pickGraph hm hp hK N) P.left) (Estimates.domain ε) := by
  intro P
  exact ⟨contDiffOn_infty.mpr fun n => (h hK N n).1.reg,
    contDiffOn_infty.mpr fun n => (h hK N n).2.reg⟩

end GsqgSingular.LateProfile.Initial
