/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripScale
public import GsqgSingular.CarrierStripPrimitiveNorm
public import GsqgSingular.CarrierPrimitive

@[expose] public section

/-!
# Coefficient bounds before spatial localization

Each homogeneous shell has the same uniform bound. This permits applying
a different cutoff and primitive correction at each degree.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open PacketBudget
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1300000

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {α ε ω μ Ω ρ L Q B : ℝ} {m p j : ℕ} {ν : Measure ℝ} {V : Weights T}
    {Z : Coeff} {φ : ℝ → ℝ} {f : ℝ → ℂ} {D : coefficientData} {r : C(T, ℝ)}

theorem price_one {a : ℕ} {ρ : ℝ}
    (hZ : ∀ j k, Regular ε (Z j k)) (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (hB : 0 ≤ B) (hj : j ∈ Finset.Icc 2 p) :
    B^j * formNorm ε ρ a a Z j ≤ finiteCost 2 p B (formNorm ε ρ a a Z) := by
  unfold finiteCost
  refine le_trans ?_ (Finset.single_le_sum (f := weighted B (formNorm ε ρ a a Z))
    (fun i _ => mul_nonneg (by positivity) (shell_nonneg hZ h₀ hε a ρ i)) hj)
  unfold weighted
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) (by simp))
    (shell_nonneg hZ h₀ hε a ρ j)

theorem member_cost (hν : Integers ν) (m : ℕ)
    (hZ : ∀ j k, Regular ε (Z j k)) (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (hV : ∀ t, V.ω t ≤ Ω) (hΩ : 0 ≤ Ω) (hρ : ∀ t, V.ρ t ≤ ρ)
    (hB : 0 ≤ B) (hw : ∀ t, V.w t = 1) (hr : ∀ t, |r t| ≤ B)
    (hj : j ∈ Finset.Icc 2 p) :
    ‖shellWave V hν m hZ r j‖ ≤
      (1+Ω)^m * finiteCost 2 p (1*B) (formNorm ε ρ m m Z) := by
  refine (norm_shellWave hν m hZ h₀ hε hV hΩ hρ (pow_nonneg hB j)
    (weight_one hw hr j)).trans ?_
  rw [mul_assoc,one_mul]
  exact mul_le_mul_of_nonneg_left (price_one hZ h₀ hε hB hj) (by positivity)

def primitiveCharge (p : ℕ) (α Ω Q ρ : ℝ) (D : coefficientData) (m : ℕ) :=
  (1+Ω)^m * finiteCost 2 p 1 (primitiveCost p Ω α Q ρ D m m)

theorem primitiveCharge_nonneg (p : ℕ) (α Q ρ : ℝ) (D : coefficientData)
    (m : ℕ) (hΩ : 0 ≤ Ω) : 0 ≤ primitiveCharge p α Ω Q ρ D m :=
  mul_nonneg (by positivity) (finiteCost_nonneg zero_le_one (fun _ _ => primitiveCost_nonneg ..))

section
variable (hν : Integers ν) (m : ℕ) (s : Solution α ε ω (L^(-40:ℝ)) φ f p Z)
    (H : Region α ε ω φ) (res : Resolves α ε ω (L^(-40:ℝ)) φ)
    (hΩ : ω ≤ Ω) (hL : 1 ≤ L)
    (hd : ∀ a, ∀ z ∈ pairs p, 0 ≤ D a z) (hc : Entries p ε (L^(-40:ℝ)) Z D)
    (hV : ∀ t, V.ω t ≤ Ω) (hρ : ∀ t, V.ρ t ≤ ρ)
    (hw : ∀ t, V.w t = 1) (hr : ∀ t, |r t| ≤ L^(-78:ℝ))
    (hj : j ∈ Finset.Icc 2 p)

include s H res hΩ hL hd hc

theorem member_series (ρ : ℝ) :
    (1+Ω)^m * finiteCost 2 p (1*L^(-78:ℝ)) (formNorm ε ρ m m Z) ≤
      tailCost Ω ρ p D m * L^2 * (L^(-78:ℝ))^2 := by
  have hΩ₀ := H.scale.trans hΩ
  obtain ⟨hμ,h₀,hm,hU,hu,_⟩ := scale_budget hL
  obtain ⟨h₂,h₁⟩ := weighted_finite_wave H s.regular zero_le_one hd hc hμ h₀.le hm ρ m m
  rw [cost_split H.small H.upper (s.mean H res)]
  refine (mul_le_mul_of_nonneg_left (add_le_add h₂ h₁) (by positivity : 0 ≤ (1+Ω)^m)).trans ?_
  let X := spaceWeight ρ m (D m)
  let C₂ := finiteCost 2 p 1 (upperMass X)
  let C₁ := finiteCost 3 p 1 (firstMass X)
  have h₂' : C₂ * (L^(-78:ℝ))^2 ≤ |C₂| * L^2 * (L^(-78:ℝ))^2 :=
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (le_mul_of_one_le_right (abs_nonneg _) hU)) (sq_nonneg _)
  have h₁' : C₁ * (L^(-40:ℝ))⁻¹^2 * (L^(-78:ℝ))^3 ≤ |C₁| * L^2 * (L^(-78:ℝ))^2 := by
    rw [show C₁ * (L^(-40:ℝ))⁻¹^2 * (L^(-78:ℝ))^3 =
      C₁ * ((L^(-40:ℝ))⁻¹^2 * L^(-78:ℝ)) * (L^(-78:ℝ))^2 by ring,hu]
    gcongr
    exact le_abs_self _
  refine (mul_le_mul_of_nonneg_left (add_le_add h₂' h₁') (by positivity : 0 ≤ (1+Ω)^m)).trans_eq ?_
  change _ = ((1+Ω)^m * (|C₂|+|C₁|)) * L^2 * (L^(-78:ℝ))^2
  ring


include hV hρ hw hr hj

theorem member_wave :
    ‖shellWave V hν m s.regular r j‖ ≤ tailCost Ω ρ p D m * L^2 * (L^(-78:ℝ))^2 := by
  exact (member_cost hν m s.regular H.small H.upper hV (H.scale.trans hΩ) hρ
    (scale_budget hL).2.1.le hw hr hj).trans (member_series m s H res hΩ hL hd hc ρ)

theorem member_pair (hω : 0 < ω)
    (hq : GraphKernel.ProfileJet ε (m+1) (fun t => (GraphLevel.signedDensity φ t : ℂ)) Q) :
    ‖shellWave V hν m (s.bundle_regular H) r j‖ +
        L^(-40:ℝ) * ‖shellWave V hν m (s.prim_regular H) r j‖ ≤
      primitiveCharge p α Ω Q ρ D m * (L^(-78:ℝ))^2 := by
  have hΩ₀ := hω.le.trans hΩ
  obtain ⟨hμ,h₀,hm,_⟩ := scale_budget hL
  have hu : L^(-40:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  have hb := s.primitive_tail H res hω hΩ hμ hu hd hc hq ρ m zero_le_one h₀.le hm
  have hx := member_cost hν m (s.bundle_regular H) H.small H.upper hV hΩ₀ hρ h₀.le hw hr hj
  have hy := member_cost hν m (s.prim_regular H) H.small H.upper hV hΩ₀ hρ h₀.le hw hr hj
  refine (add_le_add hx (mul_le_mul_of_nonneg_left hy hμ.le)).trans ?_
  rw [mul_left_comm (L^(-40:ℝ)),← mul_add,← finiteCost_add_mul,primitiveCharge,mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem member_primitive (hω : 0 < ω)
    (hq : GraphKernel.ProfileJet ε (m+1) (fun t => (GraphLevel.signedDensity φ t : ℂ)) Q) :
    ‖shellWave V hν m (s.prim_regular H) r j‖ ≤
      primitiveCharge p α Ω Q ρ D m * L^40 * (L^(-78:ℝ))^2 := by
  have h := member_pair hν m s H res hΩ hL hd hc hV hρ hw hr hj hω hq
  have hb := (le_add_of_nonneg_left (norm_nonneg _)).trans h
  have he : L^(-40:ℝ) = ((L:ℝ)^40)⁻¹ := by
    rw [Real.rpow_neg (zero_le_one.trans hL),show (40:ℝ) = ((40:ℕ):ℝ) by norm_num,
      Real.rpow_natCast]
  refine ((le_div_iff₀' (scale_budget hL).1).mpr hb).trans_eq ?_
  rw [div_eq_mul_inv,he,inv_inv]
  ring

end
end GsqgSingular.Carrier.Lift
