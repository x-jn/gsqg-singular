/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowPropagation
public import GsqgSingular.Scales

@[expose] public section

/-!
# The loss on successive scales

The separation of Q at consecutive indices permits even a crude
early shear bound Qₚ⁴ and a residual Qₚ⁻¹⁰.
-/

noncomputable section
namespace GsqgSingular.OldFlow
set_option maxRecDepth 4096
open Set Real MeasureTheory Filter Scales

/-- p and q are the two successive Q parameters, and l is the old L. -/
structure Range (K l p q T : ℝ) : Prop where
  large : 128 ≤ l
  exponential : 6*exp 8 ≤ l
  coefficient : K+1 ≤ l
  penalty : 12*K^3 ≤ l
  room : l^201 ≤ p
  time : T ≤ p
  next : p^7 ≤ q^5

variable {K l p q T B ε a : ℝ}

theorem eventually_range (K : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ i : ℕ, Range K (L b i) (Q b i) (Q b (i+1)) (Scales.T b) := by
  filter_upwards [eventually_ge_atTop 201,eventually_ge_atTop (K+1),
    eventually_ge_atTop (12*K^3),eventually_ge_atTop (6*exp 8)] with b hb h₁ h₂ h₃
  intro i
  have hb' : 0 < b := by linarith
  have hl := (L_strictMono hb').monotone (Nat.zero_le i)
  rw [L_zero] at hl
  have hb₀ : b ≤ L b i := by linarith only [Real.add_one_le_exp b,hl]
  have hlog : 201 ≤ log (L b i) := hb.trans (by simpa using Real.log_le_log (exp_pos b) hl)
  have hroom : L b i ^ 201 ≤ Q b i := by
    rw [← Real.log_le_log_iff (pow_pos (L_pos _ _) _) (Q_pos _ _),Real.log_pow,log_Q]
    push_cast
    nlinarith only [hlog]
  refine ⟨by linarith only [hb,hb₀],h₃.trans hb₀,h₁.trans hb₀,h₂.trans hb₀,hroom,?_,?_⟩
  · rw [Scales.T,L_zero]
    exact (pow_le_pow_left₀ (exp_pos _).le hl _).trans
      ((pow_le_pow_right₀ (one_lt_L hb' _).le (by decide : 40 ≤ 201)).trans hroom)
  · rw [← Real.log_le_log_iff (pow_pos (Q_pos _ _) _) (pow_pos (Q_pos _ _) _),
      Real.log_pow,Real.log_pow,log_Q,log_Q,log_L_succ]
    push_cast
    linarith only [sq_nonneg (Real.log (L b i))]

namespace Range
variable (h : Range K l p q T)
include h

theorem old_large : 128 ≤ p := by
  have hl : 1 ≤ l := by linarith [h.large]
  exact h.large.trans ((le_self_pow₀ hl (by decide : (201:ℕ) ≠ 0)).trans h.room)

theorem small :
    (K+1)*l⁻¹ ≤ 1 ∧ l⁻¹ ≤ 1/2 ∧ 12*K^3*(l⁻¹)^29 ≤ 1 := by
  have hl : 0 < l := by linarith [h.large]
  have h₁ : l⁻¹ ≤ 1/2 := (inv_le_iff_one_le_mul₀ hl).mpr (by linarith [h.large])
  refine ⟨(mul_inv_le_iff₀ hl).mpr (by simpa using h.coefficient),h₁,?_⟩
  calc
    _ ≤ l*(l⁻¹)^29 := mul_le_mul_of_nonneg_right h.penalty (by positivity)
    _ ≤ l*l⁻¹ := mul_le_mul_of_nonneg_left
      (pow_le_of_le_one (by positivity) (h₁.trans (by norm_num)) (by decide)) hl.le
    _ = 1 := mul_inv_cancel₀ hl.ne'

theorem late : lateLoss l⁻¹ ≤ p := by
  have hl : 0 < l := by linarith [h.large]
  rw [lateLoss,← pow_mul,inv_pow,div_inv_eq_mul]
  exact (mul_le_mul_of_nonneg_right h.exponential (by positivity)).trans
    (by convert h.room using 1; ring)

theorem shear (ha : 0 ≤ a) (ha' : a ≤ T) (hb : 0 ≤ B) (hb' : B ≤ p^4) :
    1 ≤ 16*shearCost B a ∧ 16*shearCost B a ≤ p^6 := by
  have hp : 1 ≤ p := by linarith [h.old_large]
  have he : B*a ≤ p^5 := by
    rw [pow_succ p 4]
    exact mul_le_mul hb' (ha'.trans h.time) ha (by positivity)
  unfold shearCost
  constructor
  · linarith only [mul_nonneg hb ha]
  rw [pow_succ p 5]
  linarith only [he,one_le_pow₀ hp (n := 5),
    mul_le_mul_of_nonneg_left h.old_large (pow_nonneg (zero_le_one.trans hp) 5)]

theorem absorb (ha : 0 ≤ a) (ha' : a ≤ T) (hb : 0 ≤ B) (hb' : B ≤ p^4)
    (he : 0 ≤ ε) (he' : ε ≤ (p⁻¹)^10) :
    shearCost B a*a*ε ≤ 1/2 := by
  have hp : 0 < p := by linarith [h.old_large]
  obtain ⟨h₁,h₂⟩ := h.shear ha ha' hb hb'
  have h₃ : shearCost B a ≤ p^6 := by linarith only [h₁,h₂]
  calc
    _ ≤ p^6*p*(p⁻¹)^10 := mul_le_mul
      (mul_le_mul h₃ (ha'.trans h.time) ha (by positivity)) he' he (by positivity)
    _ = (p⁻¹)^3 := by field_simp
    _ ≤ 1/2 := by
      have hi := (inv_le_iff_one_le_mul₀ hp).mpr (show 1 ≤ (1/2)*p by linarith [h.old_large])
      exact (pow_le_of_le_one (by positivity) (hi.trans (by norm_num)) (by decide)).trans hi

end Range
end GsqgSingular.OldFlow
end
