/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.Band
public import GsqgSingular.PVKernel
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

@[expose] public section

/-!
# Gaussian integrals for the Riesz normalization

We use angular frequency k and ordinary Lebesgue measure. A single real
sine moment will fix the sign and magnitude of the principal value kernel.
-/

noncomputable section
open Set MeasureTheory Filter Real
namespace GsqgSingular.Riesz

variable {u s A : ℝ}

/-- The Fourier character with no extra factor of 2π. -/
def wave (k x : ℝ) : ℂ := Complex.exp (-Complex.I * k * x)

theorem wave_norm (k x : ℝ) : ‖wave k x‖ = 1 := by
  rw [wave,show -Complex.I * k * x = Complex.I * ((-(k*x):ℝ):ℂ) by push_cast; ring]
  exact Complex.norm_exp_I_mul_ofReal _

theorem gaussian_wave_integrable (hu : 0 < u) (k : ℝ) :
    Integrable (fun x : ℝ => wave k x * (exp (-u*x^2) : ℂ)) := by
  refine (integrable_exp_neg_mul_sq hu).mono' (by unfold wave; fun_prop) ?_
  exact Eventually.of_forall fun x => by
    rw [norm_mul,wave_norm,one_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]

private theorem complex_sqrt (hu : 0 < u) :
    ((π:ℂ)/u)^(1/2:ℂ) = ((√(π/u):ℝ):ℂ) := by
  rw [← integral_gaussian_complex (b:=(u:ℂ)) (by simpa using hu),
    ← integral_gaussian u, ← integral_complex_ofReal]
  simp only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]

/-- Fourier transform of the horizontal Gaussian, in the conventions of
the frozen kernels. -/
theorem gaussian_wave (hu : 0 < u) (k : ℝ) :
    (∫ x : ℝ, wave k x * (exp (-u*x^2) : ℂ)) =
      ((√(π/u) * Band.damp |k| u : ℝ) : ℂ) := by
  have h := fourierIntegral_gaussian (b:=(u:ℂ)) (by simpa using hu) (-(k:ℂ))
  rw [complex_sqrt hu] at h
  simpa only [wave,Band.damp,sq_abs,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,
    Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_ofNat,neg_sq,mul_neg,neg_mul,neg_div]
    using h

theorem gaussian_cos (hu : 0 < u) :
    (∫ x : ℝ, cos x * exp (-u*x^2)) = √(π/u) * exp (-(1/(4*u))) := by
  have h := integral_re (gaussian_wave_integrable hu 1)
  rw [gaussian_wave hu] at h
  change (∫ x : ℝ, (wave 1 x * (exp (-u*x^2) : ℂ)).re) =
    ((↑(√(π/u) * Band.damp |1| u) : ℂ)).re at h
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at h
  simpa [wave,Band.damp,Complex.mul_re,Complex.mul_im,Complex.exp_re] using h

private theorem bounded_times {b f : ℝ → ℝ} (hc : Continuous b) (hb : ∀ x, |b x| ≤ 1)
    (hf : Integrable f) : Integrable (b*f) := by
  refine hf.mono (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs (b x)]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb _)

/-- Integration by parts uses an integrable product on the full line. -/
theorem gaussian_sine (hu : 0 < u) :
    (∫ x : ℝ, exp (-u*x^2) * x * sin x) = √(π/u) * exp (-(1/(4*u))) / (2*u) := by
  let f := fun x : ℝ => exp (-u*x^2)
  let g := fun x : ℝ => (-2*u) * (x * exp (-u*x^2))
  have hf : Integrable f := integrable_exp_neg_mul_sq hu
  have hg : Integrable g := (integrable_mul_exp_neg_mul_sq hu).const_mul _
  have hd (x : ℝ) : HasDerivAt f (g x) x := by
    unfold f g
    convert (((hasDerivAt_id' x).fun_pow 2).const_mul (-u)).exp using 1
    ring
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u:=sin) (u':=cos) (v:=f) (v':=g)
    (fun x _ => hasDerivAt_sin x) (fun x _ => hd x)
    (bounded_times continuous_sin abs_sin_le_one hg)
    (bounded_times continuous_cos abs_cos_le_one hf)
    (bounded_times continuous_sin abs_sin_le_one hf)
  have he : (fun x => sin x * g x) = fun x => (-2*u) * (exp (-u*x^2) * x * sin x) := by
    funext x
    unfold g
    ring
  unfold f at h
  rw [he,integral_const_mul,gaussian_cos hu] at h
  rw [eq_div_iff (by positivity)]
  linarith only [h]

theorem planar_sine (hu : 0 < u) :
    (∫ z : ℂ, exp (-(‖z‖^2 * u)) * z.re * sin z.re) =
      π / (2*u^2) * exp (-(1/(4*u))) := by
  let f : ℝ → ℝ := fun x => exp (-u*x^2) * x * sin x
  let g : ℝ → ℝ := fun y => exp (-u*y^2)
  let F : Point → ℝ := fun p => f p.1 * g p.2
  have he : (fun z : ℂ => exp (-(‖z‖^2 * u)) * z.re * sin z.re) =
      fun z => F (Complex.measurableEquivRealProd z) := by
    funext z
    change exp (-(‖z‖^2 * u)) * z.re * sin z.re = f z.re * g z.im
    rw [show -(‖z‖^2 * u) = -u*z.re^2 + -u*z.im^2 by
      rw [Complex.sq_norm,Complex.normSq_apply]; ring,exp_add]
    unfold f g
    ring
  rw [he,Complex.volume_preserving_equiv_real_prod.integral_comp']
  unfold F
  rw [Measure.volume_eq_prod,integral_prod_mul f g]
  unfold f g
  rw [gaussian_sine hu,integral_gaussian]
  calc
    _ = (√(π/u))^2 * exp (-(1/(4*u))) / (2*u) := by ring
    _ = _ := by rw [Real.sq_sqrt (div_pos pi_pos hu).le]; ring

/-- Mellin density for a positive squared radius A. -/
def mellin (s A u : ℝ) : ℝ := u ^ (s - 1) * exp (-(A*u))

theorem mellin_pos (s A : ℝ) (hu : 0 < u) : 0 < mellin s A u := by
  unfold mellin
  positivity

theorem mellin_integrable (hs : 0 < s) (hA : 0 < A) :
    IntegrableOn (mellin s A) (Ioi 0) := by
  unfold mellin
  simpa only [rpow_one,neg_mul] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (show -1 < s - 1 by linarith)
      zero_lt_one hA

theorem mellin_integral (hs : 0 < s) (hA : 0 < A) :
    (∫ u in Ioi 0, mellin s A u) = Gamma s * A ^ (-s) := by
  unfold mellin
  rw [integral_rpow_mul_exp_neg_mul_Ioi hs hA,one_div,inv_rpow hA.le,
    rpow_neg hA.le,mul_comm]

/-- Density after inversion of the heat parameter. -/
def reciprocal (s A u : ℝ) : ℝ := u ^ (-s - 1) * exp (-(A/(4*u)))

private theorem reciprocal_subst (s A : ℝ) (hu : 0 < u) :
    reciprocal s A u = (|(-1:ℝ)| * u ^ ((-1:ℝ) - 1)) • mellin s (A/4) (u ^ (-1:ℝ)) := by
  rw [reciprocal,mellin,smul_eq_mul,abs_neg,abs_one,one_mul,← rpow_mul hu.le,← mul_assoc,
    ← rpow_add hu,show (-1:ℝ) - 1 + -1 * (s-1) = -s - 1 by ring,rpow_neg_one,
    show A/(4*u) = A/4*u⁻¹ by ring]

theorem reciprocal_integrable (hs : 0 < s) (hA : 0 < A) :
    IntegrableOn (reciprocal s A) (Ioi 0) := by
  have h := (integrableOn_Ioi_comp_rpow_iff (mellin s (A/4)) (p:=-1) (by norm_num)).mpr
    (mellin_integrable hs (by positivity))
  exact h.congr_fun (fun _ hu => (reciprocal_subst s A hu).symm) measurableSet_Ioi

theorem reciprocal_mellin (hs : 0 < s) (hA : 0 < A) :
    (∫ u in Ioi 0, reciprocal s A u) = Gamma s * (A/4) ^ (-s) := by
  refine Eq.trans ?_ ((integral_comp_rpow_Ioi (mellin s (A/4)) (p:=-1) (by norm_num)).trans
    (mellin_integral hs (by positivity)))
  exact setIntegral_congr_fun measurableSet_Ioi fun _ hu => reciprocal_subst s A hu

/-- The reciprocal Gaussian integral in the principal value normalization. -/
theorem reciprocal_integral (hs : 0 < s) :
    (∫ u in Ioi (0:ℝ), u ^ (-s - 1) * exp (-(1/(4*u)))) = 4 ^ s * Gamma s := by
  refine (reciprocal_mellin hs zero_lt_one).trans ?_
  rw [one_div,inv_rpow (by norm_num : (0:ℝ) ≤ 4),rpow_neg (by norm_num : (0:ℝ) ≤ 4),
    inv_inv,mul_comm]

end GsqgSingular.Riesz
