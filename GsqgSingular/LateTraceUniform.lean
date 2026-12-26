/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateTraceTable
public import GsqgSingular.LateGraphTraceUniform

@[expose] public section

/-!
# A common threshold for all physical derivative orders

The additional cost 4ⁿ or 8ⁿ in real synthesis is absorbed using
q ≥ 8 and an increase by n in the exponent. This retains the
single scale threshold of the selected modal trajectories.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.LateProfile.Initial
open Horizontal Horizontal.VerticalJet Horizontal.Capped Propagator
open GraphLevel GraphLevel.ErrorMode


open Filter LateGraph StripTimes
open Band (Scales density)

variable {α ε R Q : ℝ} {φ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)
    (m b c : ℕ) (E C : ℝ) (hm : 0 < m)
    (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)

theorem steps_uniform :
    ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ ∀ᶠ l : ℝ in atTop,
      ∀ n, StepBudget w σ m b c E C hm hp n (a n) l := by
  obtain ⟨d,hd⟩ := Motion.traces_uniform w σ m b c E C hm hp
  refine ⟨fun n => orderCost (d (n+2) (n+2)) n,fun n => orderCost_pos _ _,?_⟩
  filter_upwards [hd,tendsto_q.eventually_ge_atTop 4] with l ht hq
  intro n D hD U Y F p G K hK N f v t A hA hcost hv i hi
  obtain ⟨x,hx⟩ := ht (n+2) (n+2) D hD p
    (p.picked hm hp hK (f i)) (p.pick_coeff hm hp hK (f i))
  exact geometric_trace hx (hv i hi) hq hA (hcost i hi)

theorem table_uniform (M i : ℕ) :
    ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ ∀ᶠ l : ℝ in atTop, ∀ n,
      SeedBudget w σ M i E n (a n) l ∧ StepBudget w σ m b c E C hm hp n (a n) l := by
  obtain ⟨s,hs,hs'⟩ := principal w σ M i E
  obtain ⟨d,_,hd'⟩ := steps_uniform w σ m b c E C hm hp
  refine ⟨fun n => max (s n) (d n),fun n => (hs n).trans_le (le_max_left _ _),?_⟩
  filter_upwards [hs',hd'] with l hv hu n
  exact ⟨(hv n).mono (le_max_left _ _),(hu n).mono (le_max_right _ _)⟩

end GsqgSingular.LateProfile.Initial
