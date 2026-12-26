/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripTrace
public import GsqgSingular.CarrierStripCore
public import GsqgSingular.LateProfileCutoff

@[expose] public section

/-!
# Moving carrier traces at arbitrary spatial order

The bound is uniform in the period and in the cutoff scale once the
whole window fits inside a half period. No lower bound on r(t) is
used in this estimate.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open LateGraph PacketBudget
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1700000

variable {α ε Ω L ω r : ℝ} {m p : ℕ} {Z : Coeff}
    {φ : ℝ → ℝ} {f : ℝ → ℂ} {D : coefficientData}

theorem local_trace (α Ω : ℝ) (b : Band.Bump ε φ) (m : ℕ)
    (hd : ∀ a, ∀ z ∈ pairs p, 0 ≤ D a z) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (G : Capped.Grid) (Δ : ℝ), 1 ≤ Δ → LateProfile.Primitive.radius Δ 0 < G.period/2 →
      ∀ {L ω r : ℝ} {Z : Coeff} {f : ℝ → ℂ}
        (_s : Solution α ε ω (L^(-40:ℝ)) φ f p Z),
      Region α ε ω φ → Resolves α ε ω (L^(-40:ℝ)) φ →
      0 < ω → ω ≤ Ω → 1 ≤ L → Entries p ε (L^(-40:ℝ)) Z D →
      0 ≤ r → r ≤ L^(-78:ℝ) →
      let η := eta G Δ 0
      let V := prim α ε ω (L^(-40:ℝ)) φ p Z
      GraphLevel.Estimates.Bounded (GraphLevel.Estimates.domain ε) m
        (C * L^2 * r^2) (traceValue 2 p 0 Z η r) ∧
      GraphLevel.Estimates.Bounded (GraphLevel.Estimates.domain ε) m
        (C * L^40 * r^2) (localizedDerivative p V η r) := by
  obtain ⟨Q,hq⟩ := GraphKernel.signed_profileJet b (m+1)
  obtain ⟨T,_,hcut⟩ := LateProfile.Window.cutoff_bound (m+1)
  let A := tracePrice p m m T * tailCost Ω 0 p D m
  let B := tracePrice p m (m+1) T * modeCharge p α Ω Q D m
  let C := max 0 (max A B)
  have ha : A ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hb : B ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,le_max_left _ _,?_⟩
  intro G Δ hΔ hP L ω r Z f s H res hω hΩ hL hc hr hr' η V
  obtain ⟨hη,hη'⟩ := hcut hΔ hP
  have h₁ : Cutoff η (m+1) T := ⟨hη,fun j hj x => hη' j hj x⟩
  have h₀ : Cutoff η m T := ⟨hη,fun j hj x => hη' j (by omega) x⟩
  exact ⟨(trace_displacement m s H res hΩ hL hd hc hr hr' h₀).enlarge
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (sq_nonneg _)) (sq_nonneg _)),
    (trace_primitive m s H res hΩ hL hd hc hr hr' hω hq h₁).enlarge
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hb (pow_nonneg (zero_le_one.trans hL) _)) (sq_nonneg _))⟩

end GsqgSingular.Carrier.Lift
