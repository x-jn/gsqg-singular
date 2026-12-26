/- Jianuo Xu. CC BY 4.0. -/
module

public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

/-!
# Physical frequency convention and sampling in the moving frame

Both prepared potentials use the mesh h = λ / Bₓ. The transform
uses angular frequency and the coefficient is normalized by the
inverse of the physical period, h/(2π).
-/

noncomputable section
open MeasureTheory Set Filter Real
open scoped FourierTransform ContDiff ComplexConjugate
namespace GsqgSingular.PreparedOld

variable {g : ℝ → ℂ} {h : ℝ}

def transform (g : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (-((ξ*x : ℝ) : ℂ)*Complex.I) * g x

def sample (h : ℝ) (g : ℝ → ℂ) (n : ℤ) : ℂ :=
  ((h/(2*π) : ℝ) : ℂ) * transform g (h*n)

theorem transform_eq (g : ℝ → ℂ) (ξ : ℝ) : transform g ξ = 𝓕 g (ξ/(2*π)) := by
  rw [Real.fourier_real_eq_integral_exp_smul, transform]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul]
  rw [← Complex.ofReal_neg]
  rw [show -2*π*x*(ξ/(2*π)) = -(ξ*x) by field_simp]

theorem transform_iteratedDeriv (hg : ContDiff ℝ ∞ g)
    (hi : ∀ n, Integrable (iteratedDeriv n g)) (n : ℕ) (ξ : ℝ) :
    transform (iteratedDeriv n g) ξ = ((ξ : ℂ)*Complex.I)^n * transform g ξ := by
  have hd := Real.fourier_iteratedDeriv (N := ⊤)
    (n := n) hg (fun j _ => hi j) le_top
  rw [transform_eq, transform_eq, hd]
  simp only [smul_eq_mul]
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  push_cast
  rw [show 2*(π:ℂ)*Complex.I*((ξ:ℂ)/(2*π)) = ξ*Complex.I by field_simp]

theorem sample_iteratedDeriv (hg : ContDiff ℝ ∞ g)
    (hi : ∀ n, Integrable (iteratedDeriv n g)) (i : ℕ) (h : ℝ) (n : ℤ) :
    sample h (iteratedDeriv i g) n =
      (((h*n : ℝ) : ℂ)*Complex.I)^i * sample h g n := by
  rw [sample, sample, transform_iteratedDeriv hg hi, mul_left_comm]

theorem norm_transform_le (g : ℝ → ℂ) (ξ : ℝ) :
    ‖transform g ξ‖ ≤ ∫ x, ‖g x‖ := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp [Complex.norm_exp]

theorem norm_sample_le (hh : 0 ≤ h) (g : ℝ → ℂ) (n : ℤ) :
    ‖sample h g n‖ ≤ h/(2*π) * ∫ x, ‖g x‖ := by
  rw [sample, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ h/(2*π) by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_transform_le _ _) (by positivity)

theorem sample_decay (hh : 0 ≤ h) (hg : ContDiff ℝ ∞ g)
    (hi : ∀ n, Integrable (iteratedDeriv n g)) (i : ℕ) (n : ℤ) :
    |h*n|^i * ‖sample h g n‖ ≤ h/(2*π) * ∫ x, ‖iteratedDeriv i g x‖ := by
  have e := norm_sample_le hh (iteratedDeriv i g) n
  rwa [sample_iteratedDeriv hg hi, norm_mul, norm_pow, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] at e

theorem sample_integrable (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (i : ℕ) : Integrable (iteratedDeriv i g) := by
  refine (hg.continuous_iteratedDeriv i (by simp)).integrable_of_hasCompactSupport ?_
  induction i with
  | zero => simpa only [iteratedDeriv_zero] using hc
  | succ i ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem sample_conj (h : ℝ) (g : ℝ → ℂ) (n : ℤ) :
    conj (sample h g n) = sample h (fun x => conj (g x)) (-n) := by
  rw [sample, sample, map_mul, Complex.conj_ofReal, transform, transform, ← integral_conj]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [← Complex.exp_conj]

theorem sample_flip (h : ℝ) (g : ℝ → ℂ) (n : ℤ) :
    sample h (fun x => g (-x)) n = sample h g (-n) := by
  rw [sample, sample, transform, transform]
  congr 1
  have he := Measure.integral_comp_mul_left (fun x : ℝ =>
    Complex.exp (-((h*n*x : ℝ) : ℂ)*Complex.I) * g (-x)) (-1)
  simpa using he.symm

end GsqgSingular.PreparedOld
