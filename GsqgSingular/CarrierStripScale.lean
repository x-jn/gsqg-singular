/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripTransfer

@[expose] public section

/-!
# Specialization to the high root and the two clock exponents
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open PacketBudget
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] {W : Weights T}
    {ν : Measure ℝ} {Z : Coeff} {p : ℕ} {r : C(T, ℝ)}
    {α ε ω μ Ω ρ B K r₀ U L : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℂ}
    {D : coefficientData}

theorem neg_cast (hL : 0 < L) (n : ℕ) : L^(-(n:ℝ)) = (L⁻¹)^n := by
  rw [Real.rpow_neg hL.le,Real.rpow_natCast,inv_pow]

theorem clock_powers (_hL : 0 < L) :
    L^(-40:ℝ) = (L⁻¹)^40 ∧ L^(-78:ℝ) = (L⁻¹)^78 ∧
      L^(-78:ℝ) = 1/L^78 := by
  have h₁ : L^(-40:ℝ) = (L⁻¹)^40 := by simp
  have h₂ : L^(-78:ℝ) = (L⁻¹)^78 := by simp
  exact ⟨h₁,h₂,by rw [h₂, inv_pow, one_div]⟩

theorem scale_budget (hL : 1 ≤ L) :
    0 < L^(-40:ℝ) ∧ 0 < L^(-78:ℝ) ∧ L^(-78:ℝ) ≤ L^(-40:ℝ) ∧
      1 ≤ L^2 ∧ (L^(-40:ℝ))⁻¹^2 * L^(-78:ℝ) = L^2 ∧ L^2*L^(-78:ℝ) ≤ 1 := by
  have hp := zero_lt_one.trans_le hL
  refine ⟨by positivity,by positivity,Real.rpow_le_rpow_of_exponent_le hL (by norm_num),
    one_le_pow₀ hL,?_,?_⟩
  · rw [← Real.rpow_neg hp.le, ← Real.rpow_two, ← Real.rpow_mul hp.le,
      ← Real.rpow_add hp, show -(-40:ℝ)*2 + -78 = 2 by norm_num, Real.rpow_two]
  · rw [← Real.rpow_two, ← Real.rpow_add hp]
    exact Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)

theorem loss_eq (hL : 0 < L) (p : ℕ) :
    L^PacketBudget.defect p = (1/L^38)^(p-1) := by
  rw [PacketBudget.defect, Real.rpow_mul_natCast hL.le]
  have h : L^(-38:ℝ) = (L⁻¹)^38 := by simp
  rw [h, inv_pow, one_div]

theorem strip_at_scale (hν : Integers ν) (m : ℕ)
    (s : Solution α ε ω (L^(-40:ℝ)) φ f p Z) (H : Region α ε ω φ)
    (res : Resolves α ε ω (L^(-40:ℝ)) φ) (hp : 1 ≤ p)
    (hd : ∀ b, ∀ z ∈ pairs p, 0 ≤ D b z) (hsize : Entries p ε (L^(-40:ℝ)) Z D)
    (hω : ∀ t, W.ω t ≤ Ω) (hΩ : 0 ≤ Ω) (hρ : ∀ t, W.ρ t ≤ ρ)
    (hL : 1 ≤ L) (hw : ∀ t, W.w t = 1) (hr : ∀ t, |r t| ≤ L^(-78:ℝ)) :
    let w := wave W hν m s.regular r p
    let v := wave W hν m s.regular r 1
    ‖v‖ ≤ leadCost Ω ρ m D * L^(-78:ℝ) ∧
      ‖w-v‖ ≤ tailCost Ω ρ p D m * L^2 * (L^(-78:ℝ))^2 ∧
      ‖w‖ ≤ totalCost Ω ρ p D m * L^(-78:ℝ) := by
  obtain ⟨hμ,h₀,hm,hU,hu,ha⟩ := scale_budget hL
  exact strip_estimates hν m s H res hp hd hsize hω hΩ hρ hμ h₀.le hm hU hu.le ha hw hr

theorem quadratic_at_scale (hν : Integers ν) (m : ℕ)
    (s : Solution α ε ω (L^(-40:ℝ)) φ f p Z) (H : Region α ε ω φ)
    (res : Resolves α ε ω (L^(-40:ℝ)) φ) (hp : 1 ≤ p)
    (hd : ∀ b, ∀ z ∈ pairs p, 0 ≤ D b z) (hsize : Entries p ε (L^(-40:ℝ)) Z D)
    (hω : ∀ t, W.ω t ≤ Ω) (hΩ : 0 ≤ Ω) (hρ : ∀ t, W.ρ t ≤ ρ)
    (hL : 1 ≤ L) (hw : ∀ t, |r t|^2 ≤ W.w t) (hr : ∀ t, |r t| ≤ L^(-78:ℝ)) :
    ‖wave W hν m s.regular r p - wave W hν m s.regular r 1‖ ≤
      tailCost Ω ρ p D m * L^2 := by
  obtain ⟨hμ,h₀,hm,hU,hu,_⟩ := scale_budget hL
  exact normalized_tail hν m s H res hp hd hsize hω hΩ hρ hμ h₀ hm hU hu.le hw hr

end GsqgSingular.Carrier.Lift
