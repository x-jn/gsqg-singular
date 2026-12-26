/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSymbol
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section

/-!
# Fourier products and almost-everywhere inversion on the line

The original spectral vectors are equivalence classes. Inversion must
therefore give equality almost everywhere before a representative can
be chosen. The frequency here uses Mathlib's 2π convention.
-/

noncomputable section
open Set MeasureTheory Filter Real
open scoped FourierTransform ContDiff
namespace GsqgSingular.Band.Smooth

variable {m f : ℝ → ℂ}

theorem fourier_phase (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 f ξ = ∫ z, Riesz.wave (2*π*ξ) z * f z := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change Complex.exp (((-2 * π * z * ξ : ℝ):ℂ) * Complex.I) * f z =
    Riesz.wave (2*π*ξ) z * f z
  rw [Riesz.wave]
  push_cast
  ring_nf

theorem fourier_zero (f : ℝ → ℂ) : 𝓕 f 0 = ∫ z, f z := by
  simp [fourier_phase,Riesz.wave]

theorem fourier_potential {q k : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (hk : 0 < k)
    (hf : Integrable f) (ξ : ℝ) :
    𝓕 (potential q k f) ξ = 𝓕 f ξ * (Riesz.multiplier q k (2*π*ξ) : ℂ) := by
  rw [fourier_phase,fourier_phase]
  exact potential_transform hq hk hf _

theorem inverse_product (hm : Integrable m) (hf : Integrable f) (ξ : ℝ) :
    𝓕 (fun z => 𝓕⁻ m z * f z) ξ = ∫ u, m u * 𝓕 f (ξ-u) := by
  let H := fun z u : ℝ => Riesz.wave (2*π*(ξ-u)) z * (f z * m u)
  have hi : Integrable (Function.uncurry H) (volume.prod volume) := by
    have h : Measurable (fun w : ℝ × ℝ => Riesz.wave (2*π*(ξ-w.2)) w.1) := by
      unfold Riesz.wave
      fun_prop
    exact (hf.mul_prod hm).bdd_mul h.aestronglyMeasurable (c := 1)
      (Eventually.of_forall fun _ => (Riesz.wave_norm _ _).le)
  have he (u : ℝ) : (∫ z, H z u) = m u * 𝓕 f (ξ-u) := by
    rw [fourier_phase,← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only [H]
    ring
  simp_rw [← he]
  rw [← integral_integral_swap hi,fourier_phase]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [Real.fourierInv_eq_fourier_neg,fourier_phase,← integral_mul_const,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only [H]
  rw [show Riesz.wave (2*π*(ξ-u)) z =
      Riesz.wave (2*π*ξ) z * Riesz.wave (2*π*(-z)) u by
    simp only [Riesz.wave,← Complex.exp_add]
    push_cast
    ring_nf]
  ring

theorem fourier_product (hm : Integrable m) (hc : Continuous m) (hh : Integrable (𝓕 m))
    (hf : Integrable f) (ξ : ℝ) :
    𝓕 (fun z => m z * f z) ξ = ∫ u, 𝓕 m u * 𝓕 f (ξ-u) := by
  simpa only [hc.fourierInv_fourier_eq hm hh] using inverse_product hh hf ξ

theorem continuous_fourier_of_integrable (hf : Integrable f) : Continuous (𝓕 f) := by
  rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr hf)]
  exact BoundedContinuousFunction.continuous _

theorem compact_iterated (hf : HasCompactSupport f) (n : ℕ) :
    HasCompactSupport (iteratedDeriv n f) := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem smooth_iterated_integrable (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (n : ℕ) :
    Integrable (iteratedDeriv n f) :=
  (hf.continuous_iteratedDeriv n (by simp)).integrable_of_hasCompactSupport (compact_iterated hc n)

theorem smooth_transform_integrable (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (𝓕 f) := by
  let C := (∫ v, ‖f v‖) + ((2 * π) ^ 2)⁻¹ * ∫ v, ‖iteratedDeriv 2 f v‖
  have h : Integrable f := hf.continuous.integrable_of_hasCompactSupport hc
  refine (integrable_inv_one_add_sq.const_mul C).mono'
    (continuous_fourier_of_integrable h).aestronglyMeasurable ?_
  refine Eventually.of_forall fun u => ?_
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  simpa only [sq_abs,C] using Real.one_add_pow_mul_norm_fourier_le
    (n := 2) (hf.of_le (by simp)) (fun n _ => smooth_iterated_integrable hf hc n) u

theorem inverse_ae (hf : Integrable f) (hi : Integrable (𝓕 f)) :
    f =ᵐ[volume] 𝓕⁻ (𝓕 f) := by
  have hc : Continuous (𝓕⁻ (𝓕 f)) := by
    rw [Real.fourierInv_eq_fourier_comp_neg]
    exact continuous_fourier_of_integrable hi.comp_neg
  apply ae_eq_of_integral_contDiff_smul_eq hf.locallyIntegrable hc.locallyIntegrable
  intro g hg hgc
  let G := fun t => (g t : ℂ)
  have hd : ContDiff ℝ ∞ G := Complex.ofRealCLM.contDiff.comp hg
  have hG : HasCompactSupport G := hgc.comp_left Complex.ofReal_zero
  have hI : Integrable G := hd.continuous.integrable_of_hasCompactSupport hG
  have h₁ := fourier_product hI hd.continuous (smooth_transform_integrable hd hG) hf 0
  have h₂ := inverse_product hi hI 0
  rw [fourier_zero] at h₁ h₂
  simp only [zero_sub] at h₁ h₂
  have he : (∫ z, G z * f z) = ∫ z, 𝓕⁻ (𝓕 f) z * G z := by
    rw [h₁,h₂,← integral_neg_eq_self (fun t => 𝓕 f t * 𝓕 G (-t)) volume]
    exact integral_congr_ae (Eventually.of_forall fun z => by simp [mul_comm])
  simpa only [G,Complex.real_smul,mul_comm] using he

end GsqgSingular.Band.Smooth
