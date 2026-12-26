/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LayerGrowth
public import GsqgSingular.ScalesUniform

@[expose] public section

/-!
# Nonempty amplitude intervals, stable under updating at the terminal length

The whole family of intervals is fixed before the number of layers.
It is needed for the fixed point on histories with a possibly nontrivial clock.
-/

noncomputable section
open Set Filter Real
namespace GsqgSingular.LayerScale
open Scales

variable {α b c C first : ℝ} {i : ℕ} {g : Lengths}

def lower (α b first C : ℝ) : ℕ → ℝ
  | 0 => first ^ α
  | i+1 => exp (-(2 * α * C) * L b i)

def upper (α b first c : ℝ) : ℕ → ℝ
  | 0 => first ^ α
  | i+1 => exp (-(α * c / 2) * L b i)

theorem lower_pos (hf : 0 < first) : 0 < lower α b first C i := by
  cases i with
  | zero => exact Real.rpow_pos_of_pos hf _
  | succ i => exact exp_pos _

theorem lower_le_upper (hα : 0 < α) (hc : c ≤ 1) (hC : 1 ≤ C) :
    lower α b first C ≤ upper α b first c := by
  rintro (_|i)
  · exact le_rfl
  · exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (by nlinarith)) (L_pos b i).le)

theorem lower_le_amplitude (hb : 0 < b) (hα : 0 < α) (hC : 1 ≤ C)
    (hp : 0 < g i (T b)) (hg : g i (T b) ≤ exp (C * L b i)) :
    lower α b first C (i+1) ≤ amplitude α b first g (i+1) := by
  have he : L b i ^ (9/10:ℝ) ≤ C * L b i :=
    (Real.rpow_le_self_of_one_le (one_lt_L hb i).le (by norm_num)).trans
      (le_mul_of_one_le_left (L_pos b i).le hC)
  have hw := div_pos (w_pos b i) hp
  rw [amplitude_succ, lower]
  apply le_trans _ (le_mul_of_one_le_left (Real.rpow_pos_of_pos hw α).le (one_le_H _ _))
  rw [← log_le_log_iff (exp_pos _) (Real.rpow_pos_of_pos hw _), log_exp, log_rpow hw,
    log_div (w_pos b i).ne' hp.ne', log_w]
  have hv := log_le_log hp hg
  rw [log_exp] at hv
  linarith only [mul_le_mul_of_nonneg_left he hα.le, mul_le_mul_of_nonneg_left hv hα.le]

def room (α b c : ℝ) : Prop :=
  ∀ i, log (H b (i+1)) ≤ (α*c/2) * L b i

theorem eventual_room (hα : 0 < α) (hc : 0 < c) :
    ∀ᶠ b : ℝ in atTop, room α b c := by
  filter_upwards [uniform_log_cost (p := 1) (q := 0) (by norm_num)
    (by norm_num) (show 0 < α*c/2 by positivity) 0 0 (3*(5/4)^2) 0] with y h
  intro i
  apply (log_le_log (H_pos y (i+1)) (H_le_Q_cube _ _)).trans
  rw [log_pow, log_Q, log_L_succ]
  have hi := h i
  rw [Real.rpow_one] at hi
  norm_num
  linarith

theorem amplitude_le_upper (hα : 0 < α) (hr : room α b c)
    (hg : exp (c * L b i) ≤ g i (T b)) :
    amplitude α b first g (i+1) ≤ upper α b first c (i+1) := by
  apply (amplitude_le hα hg).trans
  rw [upper, ← log_le_log_iff (mul_pos (H_pos _ _) (exp_pos _)) (exp_pos _),
    log_mul (H_pos _ _).ne' (exp_pos _).ne', log_exp, log_exp]
  linarith only [hr i]

theorem amplitude_bounds (hα : 0 < α) (hb : 0 < b) (hC : 1 ≤ C)
    (hr : room α b c) (hg : g i (T b) ∈ Icc (exp (c * L b i)) (exp (C * L b i))) :
    amplitude α b first g (i+1) ∈
      Icc (lower α b first C (i+1)) (upper α b first c (i+1)) :=
  ⟨lower_le_amplitude hb hα hC ((exp_pos _).trans_le hg.1) hg.2,
    amplitude_le_upper hα hr hg.1⟩

end GsqgSingular.LayerScale
