/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszShiftLeading
public import Mathlib.NumberTheory.LSeries.RiemannZeta

@[expose] public section

/-!
# The coefficient in the period shift as a Riemann zeta value
-/

noncomputable section
open Set MeasureTheory Real
namespace GsqgSingular.Riesz
open Band (Scales Bump Space density d kc Y m)

variable {q R ε b s : ℝ} {φ : ℝ → ℝ}

theorem realZeta_eq (hs : 1 < s) : (realZeta s : ℂ) = riemannZeta (s:ℂ) := by
  rw [realZeta,Complex.ofReal_tsum,zeta_eq_tsum_one_div_nat_add_one_cpow
    (show 1 < (s:ℂ).re from hs)]
  apply tsum_congr
  intro n
  rw [Real.rpow_neg (Nat.cast_nonneg _),Complex.ofReal_inv,Complex.ofReal_cpow
    (Nat.cast_nonneg _),Complex.ofReal_natCast,Nat.cast_add,Nat.cast_one,one_div]

theorem leadingShift_formula (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (hq : 0 < q) (v : Space (density φ)) (b : ℝ) :
    leadingShift (density φ) q b v =
    2*d q*q*(q+1)*(∫ z, z * GraphLevel.signedDensity φ z) *
      (riemannZeta ((q+2:ℝ):ℂ)).re * Y (density φ) v /
      deriv (fun k => m (density φ) q k 0) b := by
  rw [leadingShift,shearLead,firstMoment_signed p,← realZeta_eq (show 1 < q+2 by linarith),
    Complex.ofReal_re]

end GsqgSingular.Riesz
