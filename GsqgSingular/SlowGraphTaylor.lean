/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.PreparedOldTaylor
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# Exact translation of the finite exterior polynomial

The Taylor identity is proved by induction, differentiating in the
translation parameter. The zero high derivatives allow the insertion of
two additional shear rows even for degree zero or one.
-/

noncomputable section
set_option maxHeartbeats 650000
namespace GsqgSingular.SlowGraph
open PreparedOld

theorem series_at_zero (m : ℕ) (a : ℕ → ℂ) : series (m+1) a 0 = a 0 := by
  simp [series, Finset.sum_range_succ']

theorem translate_series (m : ℕ) (a : ℕ → ℂ) (y z : ℂ) :
    series m a (y+z) =
      series m (fun j => series (m-j) (fun q => a (q+j)) y) z := by
  induction m generalizing a z with
  | zero => simp [series]
  | succ m ih =>
    let b := fun j => series (m+1-j) (fun q => a (q+j)) y
    let f := fun w => series (m+1) a (y+w) - series (m+1) b w
    have hd (w : ℂ) : HasDerivAt f 0 w := by
      have h₁ := (series_deriv m a (y+w)).comp w ((hasDerivAt_id' w).const_add y)
      refine (h₁.sub (series_deriv m b w)).congr_deriv ?_
      rw [mul_one, sub_eq_zero, ih]
      simp only [b, Nat.add_sub_add_right, Nat.add_assoc]
    have he := is_const_of_deriv_eq_zero (fun w => (hd w).differentiableAt)
      (fun w => (hd w).deriv) z 0
    change f z = f 0 at he
    have h₀ : f 0 = 0 := by simp [f,series_at_zero,b]
    exact sub_eq_zero.mp (he.trans h₀)

theorem positive_series (N : ℕ) (a : ℕ → ℂ) (y z : ℂ) :
    (∑ i ∈ Finset.range N, iteratedDeriv (i+1) (series (N+1) a) y /
      (Nat.factorial (i+1) : ℂ) * z^(i+1)) =
      series (N+1) a (y+z) - series (N+1) a y := by
  rw [translate_series]
  conv_rhs => lhs; rw [series, Finset.sum_range_succ']
  simp only [Nat.sub_zero, Nat.add_zero, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, one_mul, add_sub_cancel_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [series_deriv_iter]
  ring

theorem positive_series_padded (N : ℕ) (a : ℕ → ℂ) (y z : ℂ) :
    (∑ i ∈ Finset.range (N+2), iteratedDeriv (i+1) (series (N+1) a) y /
      (Nat.factorial (i+1) : ℂ) * z^(i+1)) =
      series (N+1) a (y+z) - series (N+1) a y := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, positive_series]
  simp [series_deriv_iter, show N+1-(N+1+1) = 0 by omega, series]

end GsqgSingular.SlowGraph
