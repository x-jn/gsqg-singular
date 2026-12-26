/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripShell
public import GsqgSingular.CarrierTrace

@[expose] public section

/-!
# Quadratic bounds before localizing individual modes

The spectral bound is applied at the terminal amplitude. At earlier
times each degree j ≥ 2 contributes the same extra factor r².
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
set_option maxHeartbeats 1500000

variable {α ε ω μ Ω L Q r B C : ℝ} {m p j : ℕ} {k : ℤ} {Z : Coeff}
    {φ : ℝ → ℝ} {f : ℝ → ℂ} {D : coefficientData}

theorem mode_le_form (hZ : ∀ j k, Regular ε (Z j k)) (h₀ : 0 < ε)
    (hε : ε ≤ 1/10) (m : ℕ) (hk : k ∈ shell j) :
    size ε m (Z j k) ≤ formNorm ε 0 m m Z j := by
  unfold formNorm
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun l => spatial 0 m l * size ε m (Z j l))
    (fun l _ => mul_nonneg (spatial_nonneg ..) ((hZ j l).size_nonneg h₀ hε)) hk)
  apply le_mul_of_one_le_left ((hZ j k).size_nonneg h₀ hε)
  simp only [spatial,zero_mul,Real.exp_zero,one_mul]
  exact one_le_pow₀ (by simp [Horizontal.P])

theorem terminal_power (hr : 0 ≤ r) (hr' : r ≤ B) (hj : 2 ≤ j) :
    r^j * B^2 ≤ B^j * r^2 := by
  have hu := pow_le_pow_left₀ hr hr' (j-2)
  calc
    _ = r^(j-2) * (r^2 * B^2) := by rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hj]
    _ ≤ B^(j-2) * (r^2 * B^2) := mul_le_mul_of_nonneg_right hu (by positivity)
    _ = B^j * r^2 := by rw [mul_comm (r^2),← mul_assoc,← pow_add,Nat.sub_add_cancel hj]

theorem mode_quadratic (hZ : ∀ j k, Regular ε (Z j k)) (h₀ : 0 < ε)
    (hε : ε ≤ 1/10) (hB : 0 < B) (hr : 0 ≤ r) (hr' : r ≤ B)
    (hc : finiteCost 2 p (1*B) (formNorm ε 0 m m Z) ≤ C * B^2)
    (hj : j ∈ Finset.Icc 2 p) (hk : k ∈ shell j) :
    r^j * size ε m (Z j k) ≤ C * r^2 := by
  rw [one_mul] at hc
  have he := (mul_le_mul_of_nonneg_left (mode_le_form hZ h₀ hε m hk)
    (pow_nonneg hB.le j)).trans ((price_one hZ h₀ hε hB.le hj).trans hc)
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hB)
  rw [mul_right_comm (r^j)]
  refine (mul_le_mul_of_nonneg_right (terminal_power hr hr' (Finset.mem_Icc.mp hj).1)
    ((hZ j k).size_nonneg h₀ hε)).trans ?_
  rw [mul_right_comm (B^j),mul_right_comm C]
  exact mul_le_mul_of_nonneg_right he (sq_nonneg _)

section
variable (m : ℕ) (s : Solution α ε ω (L^(-40:ℝ)) φ f p Z)
    (H : Region α ε ω φ) (res : Resolves α ε ω (L^(-40:ℝ)) φ)
    (hΩ : ω ≤ Ω) (hL : 1 ≤ L)
    (hd : ∀ a, ∀ z ∈ pairs p, 0 ≤ D a z) (hc : Entries p ε (L^(-40:ℝ)) Z D)
    (hr : 0 ≤ r) (hr' : r ≤ L^(-78:ℝ))

include s H res hΩ hL hd hc hr hr'

theorem mode_displacement (hj : j ∈ Finset.Icc 2 p) (hk : k ∈ shell j) :
    r^j * size ε m (Z j k) ≤ tailCost Ω 0 p D m * L^2 * r^2 := by
  have hB := (scale_budget hL).2.1
  refine mode_quadratic s.regular H.small H.upper hB hr hr' ?_ hj hk
  refine le_trans ?_ (member_series m s H res hΩ hL hd hc 0)
  exact le_mul_of_one_le_left
    (finiteCost_nonneg (mul_nonneg zero_le_one hB.le)
      (fun i _ => shell_nonneg s.regular H.small H.upper m 0 i))
    (one_le_pow₀ (le_add_of_nonneg_right (H.scale.trans hΩ)))

def modeCharge (p : ℕ) (α Ω Q : ℝ) (D : coefficientData) (m : ℕ) :=
  finiteCost 2 p 1 (primitiveCost p Ω α Q 0 D m m)

theorem mode_primitive (hω : 0 < ω)
    (hq : GraphKernel.ProfileJet ε (m+1) (fun t => (GraphLevel.signedDensity φ t : ℂ)) Q)
    (hj : j ∈ Finset.Icc 2 p) (hk : k ∈ shell j) :
    r^j * size ε m (prim α ε ω (L^(-40:ℝ)) φ p Z j k) ≤
      modeCharge p α Ω Q D m * L^40 * r^2 := by
  obtain ⟨hμ,hB,hm,_⟩ := scale_budget hL
  have hu : L^(-40:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  have hb := s.primitive_tail H res hω hΩ hμ hu hd hc hq 0 m zero_le_one hB.le hm
  rw [finiteCost_add_mul] at hb
  have hn := finiteCost_nonneg (d := 2) (p := p) (mul_nonneg zero_le_one hB.le)
    (fun i _ => shell_nonneg (s.bundle_regular H) H.small H.upper m 0 i)
  have hv := (le_add_of_nonneg_left hn).trans hb
  refine mode_quadratic (s.prim_regular H) H.small H.upper hB hr hr' ?_ hj hk
  refine ((le_div_iff₀' hμ).mpr hv).trans_eq ?_
  have he : L^(-40:ℝ) = ((L:ℝ)^40)⁻¹ := by
    rw [Real.rpow_neg (zero_le_one.trans hL),show (40:ℝ) = ((40:ℕ):ℝ) by norm_num,
      Real.rpow_natCast]
  rw [div_eq_mul_inv,he,inv_inv,modeCharge]
  ring

end
end GsqgSingular.Carrier.Lift
