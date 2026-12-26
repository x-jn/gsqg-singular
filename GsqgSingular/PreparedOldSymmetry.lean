/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedOldProjection

@[expose] public section

/-!
# Reflection and reality at the level of the entire coefficients

The entire polynomials on the two reflected frequency fibers are
related by analytic continuation of the real symmetry. Here this is
proved term by term, including the jets at the origin.
-/

noncomputable section
open MeasureTheory Real
open scoped ComplexConjugate
namespace GsqgSingular.PreparedOld

variable {φ : Field}

theorem cut_real (Ξ h : ℝ) (φ : Field) (j : ℕ) (n : ℤ) :
    conj (cut Ξ h (evalJets φ j) n) = cut Ξ h (evalJets φ j) (-n) := by
  have he : (fun t => conj (evalJets φ j t)) = evalJets φ j :=
    funext fun t => Complex.conj_ofReal _
  simp only [cut,map_mul,Complex.conj_ofReal,sample_conj,he,Int.cast_neg,mul_neg,window_even]

theorem cut_even (he : ∀ z, φ (-z) = φ z) (Ξ h : ℝ) (j : ℕ) (n : ℤ) :
    cut Ξ h (evalJets φ j) (-n) = (-1:ℂ)^j * cut Ξ h (evalJets φ j) n := by
  have hf : (fun t => evalJets φ j (-t)) = (fun t => (-1:ℂ)^j * evalJets φ j t) :=
    funext (jet_flip he j)
  rw [cut,cut,← sample_flip,hf,sample_mul,Int.cast_neg,mul_neg,window_even,mul_left_comm]

theorem sharpHat_conj (N : ℕ) (Ξ h : ℝ) (φ : Field) (n : ℤ) (j : ℕ) (z : ℂ) :
    conj (iteratedDeriv j (sharpHat N Ξ h (evalJets φ) n) z) =
      iteratedDeriv j (sharpHat N Ξ h (evalJets φ) (-n)) (conj z) := by
  simp only [sharpHat,series_deriv_iter,series,map_sum,map_mul,map_div₀,map_pow,
    map_natCast,cut_real]

theorem sharpHat_parity (he : ∀ z, φ (-z) = φ z) (N : ℕ) (Ξ h : ℝ)
    (n : ℤ) (j : ℕ) (z : ℂ) :
    iteratedDeriv j (sharpHat N Ξ h (evalJets φ) (-n)) (-z) =
      (-1:ℂ)^j * iteratedDeriv j (sharpHat N Ξ h (evalJets φ) n) z := by
  simp only [sharpHat,series_deriv_iter,series,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [cut_even he, neg_pow, pow_add]
  have hsq : ((-1:ℂ)^q)*(-1:ℂ)^q = 1 := by rw [← mul_pow,neg_one_mul,neg_neg,one_pow]
  calc
    _ = ((-1:ℂ)^q * (-1:ℂ)^q) * ((-1:ℂ)^j *
        (z^q/(Nat.factorial q:ℂ)*cut Ξ h (evalJets φ (q+j)) n)) := by ring
    _ = _ := by rw [hsq,one_mul]

end GsqgSingular.PreparedOld
