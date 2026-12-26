/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandForm
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

/-!
# Positive Gaussian kernels on the strip

Expand the two reflected Gaussians at the same time. Their power series
give squares of real moments with nonnegative coefficients for every
interpolation between the odd (η = 0) and even (η = 2) kernels.
-/

noncomputable section
open Set MeasureTheory Real Filter
namespace GsqgSingular.Band

variable {q R ε u η : ℝ} {ν : Measure ℝ} {f : ℝ → ℝ}

def reflectedGauss (u η : ℝ) (w : ℝ × ℝ) :=
  exp (-(a w ^ 2 * u)) + (η - 1) * exp (-(r w ^ 2 * u))

def gaussCoef (u η : ℝ) (n : ℕ) :=
  (1 + (η - 1) * (-1) ^ n) * (2 * u) ^ n / (n.factorial : ℝ)

def gaussMoment (u : ℝ) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :=
  exp (-(x ^ 2 * u)) * x ^ n * f x

def gaussForm (ν : Measure ℝ) (u η : ℝ) (f : ℝ → ℝ) :=
  ∫ w, reflectedGauss u η w * cross f w ∂ν.prod ν

theorem reflection_factor (hη : η ∈ Icc (0:ℝ) 2) : |η - 1| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [hη.1,hη.2]

theorem reflectedGauss_bound (hu : 0 < u) (hη : η ∈ Icc (0:ℝ) 2) (w : ℝ × ℝ) :
    ‖reflectedGauss u η w‖ ≤ 2 := by
  rw [Real.norm_eq_abs, reflectedGauss]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (exp_pos _), abs_of_pos (exp_pos _)]
  have ha : exp (-(a w ^ 2 * u)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hr : exp (-(r w ^ 2 * u)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  linarith only [ha, mul_le_mul (reflection_factor hη) hr (exp_pos _).le zero_le_one]

theorem gaussCoef_nonneg (hu : 0 < u) (hη : η ∈ Icc (0:ℝ) 2) (n : ℕ) :
    0 ≤ gaussCoef u η n := by
  have h : |(η - 1) * (-1) ^ n| ≤ 1 := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
    exact reflection_factor hη
  have h' : 0 ≤ 1 + (η - 1) * (-1) ^ n := by linarith [(abs_le.mp h).1]
  unfold gaussCoef
  positivity

private def gaussTerm (u η : ℝ) (f : ℝ → ℝ) (n : ℕ) (w : ℝ × ℝ) :=
  gaussCoef u η n * cross (gaussMoment u n f) w

private theorem real_exp_hasSum (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private theorem gaussTerm_hasSum (u η : ℝ) (f : ℝ → ℝ) (w : ℝ × ℝ) :
    HasSum (fun n => gaussTerm u η f n w) (reflectedGauss u η w * cross f w) := by
  let t := 2 * u * w.1 * w.2
  let g := exp (-(w.1 ^ 2 * u)) * exp (-(w.2 ^ 2 * u))
  have hd : exp (-(a w ^ 2 * u)) = exp t * g := by
    unfold a g t
    rw [sq_abs, ← exp_add, ← exp_add]
    congr 1
    ring
  have hr : exp (-(r w ^ 2 * u)) = exp (-t) * g := by
    unfold r g t
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  rw [reflectedGauss, hd, hr, ← mul_assoc (η - 1), ← add_mul]
  refine (((real_exp_hasSum t).add ((real_exp_hasSum (-t)).mul_left (η - 1))).mul_right g
    |>.mul_right (cross f w)).congr_fun fun n => ?_
  dsimp only [gaussTerm, gaussCoef, gaussMoment, cross, t, g]
  rw [show (-(2 * u * w.1 * w.2)) ^ n =
      (-1 : ℝ) ^ n * (2 * u * w.1 * w.2) ^ n by rw [← mul_pow, neg_one_mul]]
  simp only [mul_pow]
  ring

variable [IsProbabilityMeasure ν]

theorem gaussMoment_integrable (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν)
    (hu : 0 < u) (n : ℕ) : Integrable (gaussMoment u n f) ν := by
  refine (hf.integrable (by norm_num)).bdd_mul (c := (5/4)^n)
    (show Measurable (fun x : ℝ => exp (-(x ^ 2 * u)) * x ^ n) by fun_prop).aestronglyMeasurable ?_
  filter_upwards [p.strip] with x hx
  have hx' : 0 ≤ x := by linarith [(s.point hx).1]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left (pow_nonneg hx' n)
    (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))).trans
      (pow_le_pow_left₀ hx' (s.point hx).2 _)

theorem gauss_integrable (hf : MemLp f 2 ν) (hu : 0 < u) (hη : η ∈ Icc (0:ℝ) 2) :
    Integrable (fun w => reflectedGauss u η w * cross f w) (ν.prod ν) := by
  have hm : Measurable (reflectedGauss u η) := by unfold reflectedGauss a r; fun_prop
  exact (cross_integrable hf).bdd_mul hm.aestronglyMeasurable
    (Eventually.of_forall (reflectedGauss_bound hu hη))

theorem gaussForm_hasSum (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν)
    (hu : 0 < u) (hη : η ∈ Icc (0:ℝ) 2) :
    HasSum (fun n => gaussCoef u η n * (∫ x, gaussMoment u n f x ∂ν) ^ 2)
      (gaussForm ν u η f) := by
  let bound := gaussTerm u η (fun x => |f x|)
  have hb (w : ℝ × ℝ) := gaussTerm_hasSum u η (fun x => |f x|) w
  have hbi : Integrable (fun w => ∑' n, bound n w) (ν.prod ν) := by
    have hg : MemLp (fun x => |f x|) 2 ν := by simpa only [Real.norm_eq_abs] using hf.norm
    refine (gauss_integrable hg hu hη).congr ?_
    exact Eventually.of_forall fun w => (hb w).tsum_eq.symm
  have hi (n : ℕ) : Integrable (gaussTerm u η f n) (ν.prod ν) := by
    have hg := gaussMoment_integrable s p hf hu n
    exact (hg.mul_prod hg).const_mul _
  have hle (n : ℕ) : ∀ᵐ w ∂ν.prod ν, ‖gaussTerm u η f n w‖ ≤ bound n w := by
    filter_upwards [p.pairs] with w hw
    have h1 : 0 ≤ w.1 := by linarith [(s.point hw.1).1]
    have h2 : 0 ≤ w.2 := by linarith [(s.point hw.2).1]
    simp only [Real.norm_eq_abs, bound, gaussTerm, cross, gaussMoment, abs_mul,
      abs_of_nonneg (gaussCoef_nonneg hu hη n), abs_of_pos (exp_pos _),
      abs_pow, abs_of_nonneg h1, abs_of_nonneg h2, le_refl]
  refine (hasSum_integral_of_dominated_convergence bound (fun n => (hi n).1) hle
    (Eventually.of_forall fun w => (hb w).summable) hbi
    (Eventually.of_forall (gaussTerm_hasSum u η f))).congr_fun fun n => ?_
  unfold gaussTerm
  rw [integral_const_mul, sq]
  exact congrArg (gaussCoef u η n * ·) (integral_prod_mul _ _).symm

theorem gaussForm_nonneg (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν)
    (hu : 0 < u) (hη : η ∈ Icc (0:ℝ) 2) : 0 ≤ gaussForm ν u η f := by
  rw [← (gaussForm_hasSum s p hf hu hη).tsum_eq]
  exact tsum_nonneg fun n => mul_nonneg (gaussCoef_nonneg hu hη n) (sq_nonneg _)

end GsqgSingular.Band
