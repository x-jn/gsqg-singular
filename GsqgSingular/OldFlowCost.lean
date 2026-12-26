/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowMargins

@[expose] public section

/-!
# A half-budget for the exterior or younger fields
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real Filter Scales
set_option maxRecDepth 4096

theorem eventually_first_separation (P : ℝ) :
    ∀ᶠ y : ℝ in atTop, ∀ w₀ : ℝ, L y 0 ^ (-P) ≤ w₀ →
      2*w y 0/w₀ ≤ separation (L y 0) := by
  have h := uniform_log_cost (p := 9/10) (q := 0) (ε := 1/10)
    (by norm_num) (by norm_num) (by norm_num) (log 2) P 0 0
  filter_upwards [h] with y hy
  intro w₀ hw
  have hp := rpow_pos_of_pos (L_pos y 0) (-P)
  have hn := mul_pos (by norm_num : (0:ℝ) < 2) (w_pos y 0)
  refine (div_le_div_of_nonneg_left hn.le hp hw).trans ?_
  rw [separation,← log_le_log_iff (div_pos hn hp) (exp_pos _),
    log_div hn.ne' hp.ne',log_mul (by norm_num) (w_pos _ _).ne',
    log_w,log_rpow (L_pos _ _),log_exp]
  linarith only [hy 0]

/-- The power of Q is fixed, and can depend on the given exponent. -/
theorem eventually_force_budget (D : ℝ) :
    ∀ᶠ y : ℝ in atTop, ∀ i : ℕ, Scales.T y * Q y (i+1)^D ≤ allowance (L y i)/2 := by
  have h := uniform_log_cost (p := 17/20) (q := 0) (ε := 1)
    (by norm_num) (by norm_num) (by norm_num) (log 2) 40 (D*(5/4)^2) 0
  filter_upwards [h,eventually_gt_atTop 0] with y hy hpos
  intro i
  have hq := rpow_pos_of_pos (Q_pos y (i+1)) D
  have hl : Scales.T y ≤ L y i ^ 40 := by
    rw [Scales.T,L_zero]
    have hx := (L_strictMono hpos).monotone (Nat.zero_le i)
    rw [L_zero] at hx
    exact pow_le_pow_left₀ (exp_pos _).le hx _
  refine (mul_le_mul_of_nonneg_right hl hq.le).trans ?_
  have hx := pow_pos (L_pos y i) 40
  rw [allowance,← log_le_log_iff (mul_pos hx hq) (div_pos (exp_pos _) (by norm_num)),
    log_mul hx.ne' hq.ne',log_pow,log_rpow (Q_pos _ _),log_Q,log_L_succ,
    log_div (exp_pos _).ne' (by norm_num),log_exp]
  push_cast
  linarith only [hy i]

def bareRadius (α l q : ℝ) := exp (α/100 * √l) * q^1000

theorem eventually_start_budget (α : ℝ) :
    ∀ᶠ y : ℝ in atTop, ∀ i : ℕ,
      2*bareRadius α (L y i) (Q y (i+1)) ≤ allowance (L y i)/2 := by
  have h := uniform_log_cost (p := 17/20) (q := 1/2) (ε := 1)
    (by norm_num) (by norm_num) (by norm_num) (2*log 2) 0 (1000*(5/4)^2) (α/100)
  filter_upwards [h] with y hy
  intro i
  have hp := pow_pos (Q_pos y (i+1)) 1000
  have hw := exp_pos (α/100 * √(L y i))
  rw [bareRadius,allowance,← log_le_log_iff (mul_pos (by norm_num) (mul_pos hw hp))
    (div_pos (exp_pos _) (by norm_num)),log_mul (by norm_num) (mul_pos hw hp).ne',
    log_mul hw.ne' hp.ne',log_exp,log_pow,log_Q,log_L_succ,log_div (exp_pos _).ne'
      (by norm_num),log_exp,sqrt_eq_rpow]
  push_cast
  linarith only [hy i]

/-- All scalar budgets and scale inequalities, with one common threshold
for the entire chain of pairs. -/
theorem eventually_path_scales (α P D K C : ℝ) :
    ∀ᶠ y : ℝ in atTop, ∀ w₀ : ℝ, L y 0 ^ (-P) ≤ w₀ → ∀ i : ℕ,
      let l := L y i
      let q := Q y (i+1)
      let v := if i = 0 then w₀ else w y (i-1)
      Range K l (Q y i) q (Scales.T y) ∧ Margins K C l (Q y i) ∧
      0 < v ∧ 2*w y i/v ≤ separation l ∧
      2*bareRadius α l q ≤ allowance l/2 ∧ Scales.T y*q^D ≤ allowance l/2 := by
  filter_upwards [eventually_range K,eventually_margins K C,
    eventually_first_separation P,eventually_separation,eventually_start_budget α,
    eventually_force_budget D] with y hr hm hf hs hb ht
  intro w₀ hw i l q v
  refine ⟨hr i,hm i,?_,?_,hb i,ht i⟩
  · unfold v
    split
    · exact (rpow_pos_of_pos (L_pos y 0) _).trans_le hw
    · exact w_pos _ _
  · unfold v l
    cases i with
    | zero => simpa using hf w₀ hw
    | succ i => simpa using hs i

end GsqgSingular.OldFlow
end
