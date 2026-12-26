/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateTraceSteps
public import GsqgSingular.LateTracePrincipal

@[expose] public section

/-!
# A common table of trace exponents for a family of physical motions

Both estimates use a power chosen before the exterior constants.
The vertical order used for the principal harmonic can differ from
the one used for each nonlinear response.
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
    {w : StripProfile α ε φ} {σ : Scales (α-1) R ε} {M i m b c n : ℕ}
    {E C a a' l : ℝ} {hm : 0 < m}
    {hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q}

theorem SeedBudget.mono (h : SeedBudget w σ M i E n a l) (ha : a ≤ a') :
    SeedBudget w σ M i E n a' l := by
  intro D b c x y P hT he hm g r₀ X hX U hv hu G K W f A hA hrep
  exact h D b c x y hT he hm hX U hv hu G K W f A (ha.trans hA) hrep

theorem StepBudget.mono (h : StepBudget w σ m b c E C hm hp n a l) (ha : a ≤ a') :
    StepBudget w σ m b c E C hm hp n a' l := by
  intro D hD U Y F p G K hK N f v t A hA
  exact h D hD p hK (N := N) f v t A (ha.trans hA)

theorem table (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)
    (m b c : ℕ) (E C : ℝ) (hm : 0 < m)
    (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q) (M i : ℕ) :
    ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ ∀ n, ∀ᶠ l : ℝ in atTop,
      SeedBudget w σ M i E n (a n) l ∧ StepBudget w σ m b c E C hm hp n (a n) l := by
  obtain ⟨s,hs,hs'⟩ := principal w σ M i E
  obtain ⟨d,_,hd'⟩ := steps w σ m b c E C hm hp
  refine ⟨fun n => max (s n) (d n),fun n => (hs n).trans_le (le_max_left _ _),?_⟩
  intro n
  filter_upwards [hs',hd' n] with l hv hu
  exact ⟨(hv n).mono (le_max_left _ _),hu.mono (le_max_right _ _)⟩

end GsqgSingular.LateProfile.Initial
