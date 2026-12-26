/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.Ladder
public import GsqgSingular.Scales

@[expose] public section

/-!
# Converting between the physical first scale and its logarithm

The frame lemmas take the initial scale as input. The summability
estimates use its logarithm. The two index conventions agree exactly,
including the first time interval and the empty product for its height.
-/

noncomputable section
namespace GsqgSingular.Ladder

open Real

theorem L_exp (b : ℝ) (i : ℕ) : L (exp b) i = Scales.L b i := by
  induction i with
  | zero => rw [L_zero, Scales.L_zero]
  | succ i h => rw [L_succ, Scales.L_succ, h]

theorem Q_exp (b : ℝ) (i : ℕ) : Q (exp b) i = Scales.Q b i := by
  rw [Q, L_exp]
  rfl

theorem H_exp (b : ℝ) (i : ℕ) : H (exp b) i = Scales.H b i := by
  induction i with
  | zero => rw [H_zero, Scales.H_zero]
  | succ i h => rw [H_succ, Scales.H_succ, Q_exp, h]

theorem time_exp (b : ℝ) : exp b ^ 40 = Scales.T b := by
  rw [Scales.T, Scales.L_zero]

theorem window_exp (b τ : ℝ) (i : ℕ) : window (exp b) τ i =
    Set.Icc (Scales.T b - τ * Scales.L b i ^ 40 / Scales.H b i) (Scales.T b) := by
  rw [window, time_exp, L_exp, H_exp]

theorem L_log {R : ℝ} (hR : 0 < R) (i : ℕ) : Scales.L (log R) i = L R i := by
  rw [← L_exp, exp_log hR]

theorem Q_log {R : ℝ} (hR : 0 < R) (i : ℕ) : Scales.Q (log R) i = Q R i := by
  rw [← Q_exp, exp_log hR]

theorem H_log {R : ℝ} (hR : 0 < R) (i : ℕ) : Scales.H (log R) i = H R i := by
  rw [← H_exp, exp_log hR]

end GsqgSingular.Ladder
