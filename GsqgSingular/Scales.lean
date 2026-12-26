/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Closed forms for the cascade scales

The first strip has index zero. The argument `b` is the logarithm of its
scale. The width `w b i` belongs to strip `i+1`, whose parent is `i`.
-/

noncomputable section

namespace GsqgSingular.Scales

def L (b : ℝ) (i : ℕ) : ℝ := Real.exp ((5/4 : ℝ)^i * b)
def Q (b : ℝ) (i : ℕ) : ℝ := Real.exp ((Real.log (L b i))^2)
def H (b : ℝ) (i : ℕ) : ℝ := Real.exp ((25/9) * ((Real.log (L b i))^2 - b^2))
def w (b : ℝ) (i : ℕ) : ℝ := Real.exp (-(L b i ^ (9/10 : ℝ)))
def T (b : ℝ) : ℝ := L b 0 ^ 40

theorem L_pos (b : ℝ) (i : ℕ) : 0 < L b i := Real.exp_pos _
theorem Q_pos (b : ℝ) (i : ℕ) : 0 < Q b i := Real.exp_pos _
theorem H_pos (b : ℝ) (i : ℕ) : 0 < H b i := Real.exp_pos _
theorem w_pos (b : ℝ) (i : ℕ) : 0 < w b i := Real.exp_pos _
theorem T_pos (b : ℝ) : 0 < T b := pow_pos (L_pos _ _) _

@[simp] theorem L_zero (b : ℝ) : L b 0 = Real.exp b := by simp [L]
@[simp] theorem Q_zero (b : ℝ) : Q b 0 = Real.exp (b^2) := by simp [Q]
@[simp] theorem H_zero (b : ℝ) : H b 0 = 1 := by simp [H]

theorem log_L (b : ℝ) (i : ℕ) :
    Real.log (L b i) = (5/4 : ℝ)^i * b := Real.log_exp _

theorem log_Q (b : ℝ) (i : ℕ) :
    Real.log (Q b i) = (Real.log (L b i))^2 := Real.log_exp _

theorem log_H (b : ℝ) (i : ℕ) :
    Real.log (H b i) = (25/9) * ((Real.log (L b i))^2 - b^2) := Real.log_exp _

theorem log_w (b : ℝ) (i : ℕ) :
    Real.log (w b i) = -(L b i ^ (9/10 : ℝ)) := Real.log_exp _

theorem log_L_succ (b : ℝ) (i : ℕ) :
    Real.log (L b (i+1)) = 5/4 * Real.log (L b i) := by
  rw [log_L, log_L, pow_succ]
  ring

theorem L_succ (b : ℝ) (i : ℕ) : L b (i+1) = L b i ^ (5/4 : ℝ) := by
  rw [Real.rpow_def_of_pos (L_pos b i), mul_comm, ← log_L_succ, Real.exp_log (L_pos _ _)]

theorem Q_succ (b : ℝ) (i : ℕ) : Q b (i+1) = Q b i ^ (25/16 : ℝ) := by
  rw [Real.rpow_def_of_pos (Q_pos b i), log_Q, Q, log_L_succ]
  congr 1
  ring

theorem H_succ (b : ℝ) (i : ℕ) : H b (i+1) = Q b (i+1) * H b i := by
  unfold H Q
  rw [← Real.exp_add, log_L_succ]
  congr 1
  ring

theorem H_le_Q_cube (b : ℝ) (i : ℕ) : H b i ≤ Q b i ^ 3 := by
  unfold H Q
  rw [← Real.exp_natCast_mul, Real.exp_le_exp]
  push_cast
  linarith only [sq_nonneg (Real.log (L b i)), sq_nonneg b]

theorem one_le_Q (b : ℝ) (i : ℕ) : 1 ≤ Q b i := Real.one_le_exp (sq_nonneg _)

theorem one_le_H (b : ℝ) (i : ℕ) : 1 ≤ H b i := by
  induction i with
  | zero => rw [H_zero]
  | succ i ih =>
    rw [H_succ]
    exact ih.trans (le_mul_of_one_le_left (H_pos _ _).le (one_le_Q _ _))

theorem Q_succ_le_H_succ (b : ℝ) (i : ℕ) : Q b (i+1) ≤ H b (i+1) := by
  rw [H_succ]
  exact le_mul_of_one_le_right (Q_pos _ _).le (one_le_H _ _)

theorem w_lt_one (b : ℝ) (i : ℕ) : w b i < 1 :=
  Real.exp_lt_one_iff.mpr (neg_neg_of_pos (Real.rpow_pos_of_pos (L_pos b i) _))

variable {b : ℝ}

theorem log_L_pos (hb : 0 < b) (i : ℕ) : 0 < Real.log (L b i) := by
  rw [log_L]
  positivity

theorem one_lt_L (hb : 0 < b) (i : ℕ) : 1 < L b i :=
  (Real.log_pos_iff (L_pos _ _).le).mp (log_L_pos hb i)

theorem one_lt_Q (hb : 0 < b) (i : ℕ) : 1 < Q b i :=
  Real.one_lt_exp_iff.mpr (pow_pos (log_L_pos hb i) _)

theorem L_strictMono (hb : 0 < b) : StrictMono (L b) := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  rw [L_succ]
  exact Real.self_lt_rpow_of_one_lt (one_lt_L hb _) (by norm_num)

theorem Q_strictMono (hb : 0 < b) : StrictMono (Q b) := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  rw [Q_succ]
  exact Real.self_lt_rpow_of_one_lt (one_lt_Q hb _) (by norm_num)

theorem H_strictMono (hb : 0 < b) : StrictMono (H b) := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  rw [H_succ]
  exact lt_mul_of_one_lt_left (H_pos _ _) (one_lt_Q hb _)

theorem w_strictAnti (hb : 0 < b) : StrictAnti (w b) := by
  intro i j hij
  exact Real.exp_strictMono (neg_lt_neg (Real.rpow_lt_rpow (L_pos _ _).le
    (L_strictMono hb hij) (by norm_num : (0:ℝ) < 9/10)))

end GsqgSingular.Scales
