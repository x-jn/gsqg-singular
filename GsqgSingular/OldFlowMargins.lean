/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowScales
public import GsqgSingular.ScalesUniform

@[expose] public section

/-!
# Uniform margins for the physical path budget

These bounds depend on the fixed coefficients only through the lower
threshold on the first scale. The index and the truncation are free.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real Filter Scales
set_option maxRecDepth 4096

def separation (l : ℝ) := exp (-(9/10) * l^(9/10 : ℝ))
def allowance (l : ℝ) := exp (l^(17/20 : ℝ))
def radius (l : ℝ) := exp (-(3/4) * l^(9/10 : ℝ))
def target (l : ℝ) := exp (-(7/10) * l^(9/10 : ℝ))
def oldStretch (J l : ℝ) := 2 * exp (J * l^(4/5 : ℝ))

structure Margins (K J l p : ℝ) : Prop where
  early : 16*p^6*separation l*allowance l ≤ radius l
  physical : 2*oldStretch J l^2*radius l ≤ target l
  late : 2*target l ≤ (l⁻¹)^38
  small : (1+2*K^2)*l⁻¹ < 1

theorem eventually_margins (K J : ℝ) :
    ∀ᶠ y : ℝ in atTop, ∀ i : ℕ, Margins K J (L y i) (Q y i) := by
  have h₁ := uniform_log_cost (p := 9/10) (q := 17/20) (ε := 3/20)
    (by norm_num) (by norm_num) (by norm_num) (log 16) 0 6 1
  have h₂ := uniform_log_cost (p := 9/10) (q := 4/5) (ε := 1/20)
    (by norm_num) (by norm_num) (by norm_num) (3*log 2) 0 0 (2*J)
  have h₃ := uniform_log_cost (p := 9/10) (q := 0) (ε := 7/10)
    (by norm_num) (by norm_num) (by norm_num) (log 2) 38 0 0
  have h₄ := eventually_all_L (P := fun l => 1+2*K^2 < l) (eventually_gt_atTop _)
  filter_upwards [h₁,h₂,h₃,h₄] with y h₁ h₂ h₃ h₄
  intro i
  have hl := L_pos y i
  have hp := Q_pos y i
  refine ⟨?_,?_,?_,?_⟩
  · unfold separation allowance radius
    rw [← log_le_log_iff (by positivity) (exp_pos _)]
    simp only [log_mul (by positivity : (16:ℝ)*Q y i^6*exp (-(9/10)*L y i^(9/10:ℝ)) ≠ 0)
      (exp_pos _).ne',log_mul (by positivity : (16:ℝ)*Q y i^6 ≠ 0) (exp_pos _).ne',
      log_mul (by norm_num : (16:ℝ) ≠ 0) (pow_pos hp 6).ne',log_pow,log_Q,log_exp]
    push_cast
    linarith only [h₁ i]
  · unfold oldStretch radius target
    rw [← log_le_log_iff (by positivity) (exp_pos _),
      log_mul (by positivity) (exp_pos _).ne',log_mul (by norm_num) (by positivity),
      log_pow,log_mul (by norm_num) (exp_pos _).ne',log_exp,log_exp,log_exp]
    push_cast
    linarith only [h₂ i]
  · unfold target
    rw [← log_le_log_iff (by positivity) (by positivity),
      log_mul (by norm_num) (exp_pos _).ne',log_exp,log_pow,log_inv]
    push_cast
    linarith only [h₃ i]
  · rw [mul_inv_lt_iff₀ hl,one_mul]
    exact h₄ i

variable {K J l p q T B E a : ℝ}

theorem Margins.late_charge (h : Margins K J l p) (hl : 0 ≤ l) (hp : 1 ≤ p) :
    target l + separation l*allowance l ≤ (l⁻¹)^38 := by
  have hr : radius l ≤ target l := by
    unfold radius target
    rw [exp_le_exp]
    linarith only [Real.rpow_nonneg hl (9/10 : ℝ)]
  have hm : 1 ≤ 16*p^6 := by linarith only [one_le_pow₀ hp (n := 6)]
  have hh : 0 ≤ separation l*allowance l := by unfold separation allowance; positivity
  linarith only [h.late,h.early,hr,mul_le_mul_of_nonneg_right hm hh]

theorem Margins.early_charge (h : Margins K J l p) (hr : Range K l p q T)
    (ha : 0 ≤ a) (ha' : a ≤ T) (hb : 0 ≤ B) (hb' : B ≤ p^4)
    (he : 0 ≤ E) (he' : E ≤ (p⁻¹)^10) :
    shearCost B a*(a*(E*radius l)+4*separation l*allowance l) < radius l := by
  have hp := hr.absorb ha ha' hb hb' he he'
  have hc := (hr.shear ha ha' hb hb').2
  have hh : 0 ≤ separation l*allowance l := by unfold separation allowance; positivity
  have hw : 0 < radius l := exp_pos _
  linarith only [h.early,hw,mul_le_mul_of_nonneg_right hp hw.le,
    mul_le_mul_of_nonneg_right hc hh]

theorem eventually_separation :
    ∀ᶠ y : ℝ in atTop, ∀ i : ℕ, 2*w y (i+1) / w y i ≤ separation (L y (i+1)) := by
  have h := uniform_log_cost (p := 9/8) (q := 9/10) (ε := 1/10)
    (by norm_num) (by norm_num) (by norm_num) (log 2) 0 0 1
  filter_upwards [h] with y hy
  intro i
  unfold separation
  rw [← log_le_log_iff (div_pos (mul_pos (by norm_num) (w_pos _ _)) (w_pos _ _)) (exp_pos _),
    log_div (mul_pos (by norm_num) (w_pos _ _)).ne' (w_pos _ _).ne',
    log_mul (by norm_num) (w_pos _ _).ne',log_w,log_w,log_exp,L_succ,
    ← Real.rpow_mul (L_pos _ _).le,show (5/4 : ℝ) * (9/10) = 9/8 by norm_num]
  linarith only [hy i]

end GsqgSingular.OldFlow
end
