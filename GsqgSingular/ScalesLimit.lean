/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Scales
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-!
# Growth rates and terminal windows

For each fixed base, the heights tend to infinity. Time intervals
`Lᵐ / H` decay by at least the factor exp(−1) once log L exceeds
both 1 and m. The exact logarithmic ratios are limits on the tail
where the denominators are strictly positive.
-/

noncomputable section

open Filter
open scoped Topology
namespace GsqgSingular.Scales

variable {b : ℝ}

theorem log_L_add (b : ℝ) (i k : ℕ) :
    Real.log (L b (i+k)) = (5/4 : ℝ)^k * Real.log (L b i) := by
  rw [log_L, log_L, pow_add]
  ring

theorem L_add (b : ℝ) (i k : ℕ) :
    L b (i+k) = L b i ^ ((5/4 : ℝ)^k) := by
  rw [Real.rpow_def_of_pos (L_pos _ _), mul_comm, ← log_L_add, Real.exp_log (L_pos _ _)]

theorem tendsto_log_L (hb : 0 < b) : Tendsto (fun i => Real.log (L b i)) atTop atTop := by
  simp_rw [log_L]
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 5/4)).atTop_mul_const hb

theorem tendsto_L (hb : 0 < b) : Tendsto (L b) atTop atTop := by
  simpa only [Function.comp_def, Real.exp_log (L_pos _ _)] using
    Real.tendsto_exp_atTop.comp (tendsto_log_L hb)

theorem tendsto_log_Q (hb : 0 < b) : Tendsto (fun i => Real.log (Q b i)) atTop atTop := by
  simp_rw [log_Q]
  exact (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_log_L hb)

theorem tendsto_Q (hb : 0 < b) : Tendsto (Q b) atTop atTop := by
  simpa only [Function.comp_def, Real.exp_log (Q_pos _ _)] using
    Real.tendsto_exp_atTop.comp (tendsto_log_Q hb)

theorem Q_le_H (b : ℝ) {i : ℕ} (hi : 1 ≤ i) : Q b i ≤ H b i := by
  cases i with
  | zero => exact (Nat.not_succ_le_zero _ hi).elim
  | succ j => exact Q_succ_le_H_succ b j

theorem log_H_pos (hb : 0 < b) {i : ℕ} (hi : 1 ≤ i) : 0 < Real.log (H b i) :=
  Real.log_pos ((one_lt_Q hb i).trans_le (Q_le_H b hi))

theorem tendsto_H (hb : 0 < b) : Tendsto (H b) atTop atTop :=
  tendsto_atTop_mono' atTop ((eventually_ge_atTop 1).mono fun _ hi => Q_le_H b hi)
    (tendsto_Q hb)

theorem tendsto_log_H (hb : 0 < b) : Tendsto (fun i => Real.log (H b i)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_H hb)

theorem tendsto_w (hb : 0 < b) : Tendsto (w b) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 9/10)).comp (tendsto_L hb))

theorem tendsto_H_div_T (hb : 0 < b) : Tendsto (fun i => H b i / T b) atTop atTop :=
  (tendsto_H hb).atTop_div_const (T_pos b)

theorem tendsto_T_div_H (hb : 0 < b) : Tendsto (fun i => T b / H b i) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_H hb)

/-- This bound is uniform in the number of strips and in the base above one. -/
theorem H_sum_le (hb : 1 ≤ b) (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), H b i ≤ 2 * H b n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hQ : 2 ≤ Q b (n+1) := by
      refine le_trans ?_ ((Q_strictMono (zero_lt_one.trans_le hb)).monotone (Nat.zero_le _))
      rw [Q_zero]
      exact le_trans (by nlinarith only [hb]) (Real.add_one_le_exp (b^2))
    have hh : 2 * H b n ≤ H b (n+1) := by
      rw [H_succ]
      exact mul_le_mul_of_nonneg_right hQ (H_pos _ _).le
    rw [Finset.sum_range_succ]
    linarith only [ih, hh]

/-- Exponent 39 gives the lower window, 40 the activation window up to
a fixed factor, and 41 the regular-prefix cutoff. -/
def window (b m : ℝ) (i : ℕ) := L b i ^ m / H b i

theorem window_pos (b m : ℝ) (i : ℕ) : 0 < window b m i :=
  div_pos (Real.rpow_pos_of_pos (L_pos _ _) _) (H_pos _ _)

theorem log_window (b m : ℝ) (i : ℕ) :
    Real.log (window b m i) = m * Real.log (L b i) - Real.log (H b i) := by
  have h := Real.rpow_pos_of_pos (L_pos b i) m
  rw [window, Real.log_div h.ne' (H_pos _ _).ne', Real.log_rpow (L_pos _ _)]

theorem log_window_step (b m : ℝ) (i : ℕ) :
    Real.log (window b m (i+1)) - Real.log (window b m i) =
      m/4 * Real.log (L b i) - 25/16 * (Real.log (L b i))^2 := by
  rw [log_window, log_window, log_H, log_H, log_L_succ]
  ring

theorem window_step {m : ℝ} {i : ℕ} (hi : max 1 m ≤ Real.log (L b i)) :
    window b m (i+1) ≤ Real.exp (-1) * window b m i := by
  have h₁ := (le_max_left _ _).trans hi
  have hm := (le_max_right _ _).trans hi
  rw [← Real.log_le_log_iff (window_pos _ _ _) (mul_pos (Real.exp_pos _) (window_pos _ _ _)),
    Real.log_mul (Real.exp_pos _).ne' (window_pos _ _ _).ne', Real.log_exp]
  have h₂ := mul_le_mul_of_nonneg_right hm (zero_le_one.trans h₁)
  nlinarith only [log_window_step b m i, h₂, h₁]

theorem window_eventually (hb : 0 < b) (m : ℝ) :
    ∀ᶠ i in atTop, window b m (i+1) ≤ Real.exp (-1) * window b m i :=
  ((tendsto_log_L hb).eventually_ge_atTop (max 1 m)).mono fun _ => window_step

theorem summable_window (hb : 0 < b) (m : ℝ) : Summable (window b m) := by
  refine summable_of_ratio_norm_eventually_le
    (Real.exp_lt_one_iff.mpr (by norm_num : (-1:ℝ) < 0)) ?_
  filter_upwards [window_eventually hb m] with i hi
  simpa only [Real.norm_of_nonneg (window_pos _ _ _).le] using hi

theorem tendsto_window (hb : 0 < b) (m : ℝ) : Tendsto (window b m) atTop (𝓝 0) :=
  (summable_window hb m).tendsto_atTop_zero

theorem tendsto_pow_div_H (hb : 0 < b) (m : ℕ) :
    Tendsto (fun i => L b i ^ m / H b i) atTop (𝓝 0) := by
  have h := tendsto_window hb m
  unfold window at h
  simpa only [Real.rpow_natCast] using h

theorem tendsto_log_L_div_log_H (hb : 0 < b) :
    Tendsto (fun i => Real.log (L b i) / Real.log (H b i)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_log_L hb).inv_tendsto_atTop
  · filter_upwards [eventually_ge_atTop 1] with i hi
    exact div_nonneg (log_L_pos hb i).le (log_H_pos hb hi).le
  · filter_upwards [eventually_ge_atTop 1] with i hi
    change Real.log (L b i) / Real.log (H b i) ≤ (Real.log (L b i))⁻¹
    rw [← one_div, div_le_div_iff₀ (log_H_pos hb hi) (log_L_pos hb i), one_mul,
      ← sq, ← log_Q]
    exact Real.log_le_log (Q_pos _ _) (Q_le_H b hi)

theorem log_H_step (b : ℝ) (i : ℕ) :
    Real.log (H b (i+1)) = 25/16 * Real.log (H b i) + 25/16 * b^2 := by
  rw [log_H, log_H, log_L_succ]
  ring

theorem tendsto_log_H_ratio (hb : 0 < b) :
    Tendsto (fun i => Real.log (H b (i+1)) / Real.log (H b i)) atTop (𝓝 (25/16)) := by
  have h : Tendsto (fun i => 25/16 + (25/16 * b^2) / Real.log (H b i))
      atTop (𝓝 (25/16 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_log_H hb))
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with i hi
  rw [log_H_step, add_div, mul_div_cancel_right₀ _ (log_H_pos hb hi).ne']

theorem tendsto_log_window_ratio (hb : 0 < b) {c : ℝ} (hc : 0 < c) (m : ℝ) :
    Tendsto (fun i => Real.log ((c * window b m i)⁻¹) / Real.log (H b i)) atTop (𝓝 1) := by
  have h : Tendsto (fun i => 1 - m * (Real.log (L b i) / Real.log (H b i)) -
      Real.log c / Real.log (H b i)) atTop (𝓝 (1 - m * 0 - 0)) :=
    (tendsto_const_nhds.sub ((tendsto_log_L_div_log_H hb).const_mul m)).sub
      (tendsto_const_nhds.div_atTop (tendsto_log_H hb))
  rw [mul_zero, sub_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with i hi
  rw [Real.log_inv, Real.log_mul hc.ne' (window_pos _ _ _).ne', log_window,
    neg_div, add_div, sub_div, div_self (log_H_pos hb hi).ne']
  ring

theorem tendsto_window_mul_H (hb : 0 < b) {m : ℝ} (hm : 0 < m) :
    Tendsto (fun i => window b m i * H b i) atTop atTop := by
  simp only [window, div_mul_cancel₀ _ (H_pos _ _).ne']
  exact (tendsto_rpow_atTop hm).comp (tendsto_L hb)

theorem H_le_Q_rpow (b : ℝ) (i : ℕ) : H b i ≤ Q b i ^ (25/9 : ℝ) := by
  rw [← Real.log_le_log_iff (H_pos _ _) (Real.rpow_pos_of_pos (Q_pos _ _) _),
    Real.log_rpow (Q_pos _ _), log_H, log_Q]
  linarith only [sq_nonneg b]

theorem H_le_Q_succ_rpow (b : ℝ) (i : ℕ) : H b i ≤ Q b (i+1) ^ (16/9 : ℝ) := by
  rw [← Real.log_le_log_iff (H_pos _ _) (Real.rpow_pos_of_pos (Q_pos _ _) _),
    Real.log_rpow (Q_pos _ _), log_H, log_Q, log_L_succ]
  linarith only [sq_nonneg b]

theorem T_le_pow (hb : 0 < b) (i : ℕ) : T b ≤ L b i ^ 40 :=
  pow_le_pow_left₀ (L_pos _ _).le ((L_strictMono hb).monotone (Nat.zero_le i)) _

theorem tendsto_L_div_succ (hb : 0 < b) :
    Tendsto (fun i => L b i / L b (i+1)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (show (0:ℝ) < 5/4 - 1 by norm_num)).comp (tendsto_L hb)
  simpa only [Function.comp_def, neg_sub, Real.rpow_sub (L_pos _ _), Real.rpow_one, L_succ]
    using h

theorem tendsto_rpow_div_Q (hb : 0 < b) (m : ℝ) :
    Tendsto (fun i => L b i ^ m / Q b i) atTop (𝓝 0) := by
  have h : Tendsto (fun i => Real.log (L b i) ^ 2 - Real.log (L b i) * m) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_log_L hb)
    filter_upwards [(tendsto_log_L hb).eventually_ge_atTop (m+1)] with i hi
    linarith only [mul_le_mul_of_nonneg_left hi (log_L_pos hb i).le]
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp h).congr ?_
  intro i
  simp only [Function.comp_def, neg_sub, Real.exp_sub, Q,
    Real.rpow_def_of_pos (L_pos _ _)]

end GsqgSingular.Scales
