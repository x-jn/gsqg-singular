/- The packing conditions use Jianuo Xu's TrialInitialScales.lean, CC BY 4.0.
   The explicit bound below applies to the base already selected by the model. -/
module

public import GsqgSingular.TrialInitialScales

@[expose] public section

/-!
# Packing at the selected base

The finite model assignments are made at a particular b. A direct
estimate at b ≥ 40 avoids having to enlarge b after that selection.
-/

noncomputable section
open Real
namespace GsqgSingular.StrictPeak

open Scales TrialInitial

variable {α b m : ℝ}

theorem log_square {s : ℝ} (hs : 40 ≤ s) :
    (2:ℝ)^20 * (s/5)^2 ≤ exp (s * (9/10)) := by
  have h₁ : (2:ℝ)^20 ≤ exp (s/2) := by
    have h₂ : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
    refine (pow_le_pow_left₀ (by norm_num) h₂ 20).trans ?_
    rw [← exp_natCast_mul,exp_le_exp]
    push_cast
    linarith
  have h₂ : s/5 ≤ exp (s/5) := by linarith only [add_one_le_exp (s/5)]
  refine (mul_le_mul h₁ (pow_le_pow_left₀ (by linarith) h₂ 2)
    (sq_nonneg _) (exp_pos _).le).trans_eq ?_
  rw [sq,← exp_add,← exp_add]
  congr 1
  ring

theorem extent_tiny (hu : α < 2) (hb : 40 ≤ b) (i : ℕ) :
    extent α b i * w b i ≤ 1 := by
  have hb' : 0 < b := by linarith
  have hL : 40 ≤ log (L b i) := by
    rw [log_L]
    exact hb.trans (le_mul_of_one_le_left hb'.le (one_le_pow₀ (by norm_num)))
  have hq := log_square hL
  rw [← rpow_def_of_pos (L_pos _ _)] at hq
  have hs : √(L b i) ≤ L b i ^ (9/10 : ℝ) := by
    rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le (one_lt_L hb' i).le (by norm_num)
  have hα := mul_le_mul_of_nonneg_right hu.le (sqrt_nonneg (L b i))
  have hQ := Q_pos b (i+1)
  have hw := w_pos b i
  unfold extent OldFlow.bareRadius
  rw [← log_le_log_iff (by positivity) zero_lt_one, log_one,
    log_mul (by positivity) hw.ne', log_w, log_mul (exp_pos _).ne' (pow_pos hQ 1000).ne',
    log_exp,log_pow,log_Q,log_L_succ]
  push_cast
  linarith only [hα,hs,hq,sq_nonneg (log (L b i))]

theorem fits_at (ha : 1 < α) (hu : α < 2) (hb : 40 ≤ b) (hm : 0 ≤ m) (i : ℕ) :
    Fit (extent α b i) (blur b m i) (w b i) := by
  have hr : 2 ≤ extent α b i := by
    linarith [extent_lower α (show 10 ≤ b by linarith) i,base_le ha b i]
  have hq := one_le_rpow (one_le_Q b (i+1)) hm
  refine ⟨hr,extent_tiny hu hb i,w_pos _ _,blur_pos _ _ _,?_⟩
  rw [blur,show -200 * Q b (i+1)^m = -(200 * Q b (i+1)^m) by ring,
    exp_neg,inv_eq_one_div]
  exact one_div_lt_one_div_of_lt (by norm_num)
    (by linarith [add_one_le_exp (200*Q b (i+1)^m)])

end GsqgSingular.StrictPeak
