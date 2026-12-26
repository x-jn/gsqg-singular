/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedOldField
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section

/-!
# Polynomial structure of the stream and the samples

These statements apply at every scale, with the degree bound kept in
the conclusion. The coefficients at the vertical origin are exactly
the filtered samples and vanish above the chosen degree.
-/

noncomputable section
namespace GsqgSingular.PreparedOld

variable {α C₀ C H lo l : ℝ}

def verticalPoly {K : Type*} [CommSemiring K] (N : ℕ) (a : ℕ → K) : Polynomial K :=
  ∑ j ∈ Finset.range (N+1), Polynomial.C (a j) * Polynomial.X ^ j

theorem verticalPoly_degree {K : Type*} [CommSemiring K] (N : ℕ) (a : ℕ → K) :
    (verticalPoly N a).natDegree ≤ N := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
    (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

theorem verticalPoly_eval {K : Type*} [CommSemiring K] (N : ℕ) (a : ℕ → K) (y : K) :
    (verticalPoly N a).eval y = ∑ j ∈ Finset.range (N+1), a j * y ^ j := by
  simp only [verticalPoly,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X]

theorem stream_polynomial (C H lam : ℝ) (P : Input α C₀ l) (x : ℝ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ degree C l ∧
      ∀ y : ℝ, p.eval y = stream C H lam P (x,y) := by
  let a (j : ℕ) := low (cutoff α C C₀ l) (spacing H l lam) (data P j) x
  refine ⟨verticalPoly (degree C l) (fun j => (a j).re / j.factorial),
    verticalPoly_degree _ _,?_⟩
  intro y
  rw [verticalPoly_eval]
  change _ = (series (degree C l + 1) a y).re
  rw [series,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Complex.ofReal_pow,← Complex.ofReal_natCast,← Complex.ofReal_div,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem coeff_polynomial (C H lam : ℝ) (P : Input α C₀ l) (n : ℤ) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ degree C l ∧
      ∀ z : ℂ, p.eval z = coeff C H lam P n z := by
  let a (j : ℕ) := cut (cutoff α C C₀ l) (spacing H l lam) (data P j) n
  refine ⟨verticalPoly (degree C l) (fun j => a j / j.factorial),
    verticalPoly_degree _ _,?_⟩
  intro z
  rw [verticalPoly_eval]
  change _ = series (degree C l + 1) a z
  rw [series]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem series_origin {N : ℕ} (h : 0 < N) (a : ℕ → ℂ) : series N a 0 = a 0 := by
  cases N with
  | zero => omega
  | succ N => simp [series,Finset.sum_range_succ']

theorem coeff_jet (C H lam : ℝ) (P : Input α C₀ l) (n : ℤ) {j : ℕ} (hj : j ≤ degree C l) :
    iteratedDeriv j (coeff C H lam P n) 0 =
      (window (cutoff α C C₀ l) (lam * (grid H l).freq n):ℂ) *
        sample (spacing H l lam) (data P j) n := by
  rw [coeff,sharpHat,series_deriv_iter,series_origin (by omega),zero_add,cut]
  rw [show spacing H l lam * n = lam * (grid H l).freq n from mesh_freq (grid H l) lam n]

theorem coeff_jet_tail (C H lam : ℝ) (P : Input α C₀ l) (n : ℤ) {j : ℕ}
    (hj : degree C l < j) (z : ℂ) : iteratedDeriv j (coeff C H lam P n) z = 0 := by
  rw [coeff,sharpHat,series_deriv_iter,Nat.sub_eq_zero_of_le hj]
  simp [series]

end GsqgSingular.PreparedOld
