/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Interaction

@[expose] public section

/-!
# Fourier form of transport at finite spatial regularity

Only one Wiener moment is required for the scalar in the velocity
law. The transported scalar needs one continuous derivative.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set MeasureTheory Synthesis
open scoped Real ContDiff

variable {f g : Field} {v : Point → Point} {α : ℝ}

theorem inversion (hf : Continuous f) (hp : Periodic f)
    (hs : Summable fun k => ‖fourier f k‖) : realSeries (fourier f) = f := by
  have h : Continuous (series (fourier f)) :=
    continuous_tsum (fun k => continuous_const.mul (basis_smooth k).continuous)
      hs (fun k x => by rw [norm_mul,basis_norm,mul_one])
  exact FourierUnique.fourier_injective (Complex.continuous_re.comp h) hf
    (realSeries_periodic _) hp (coefficient (fourier_symmetric f) hs)

theorem coeff_summable (hu : α ≤ 2)
    (hf : Summable fun k => Decay.weight k * ‖fourier f k‖)
    {d : Mode → ℝ} (hd : ∀ k, |d k| ≤ Decay.weight k) :
    Summable fun k => ‖coeff α f d k‖ := by
  refine hf.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro k
  simp only [coeff,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (abs_nonneg _) (symbol_bound _ hu k)).trans (hd k)) (norm_nonneg _)

theorem product_hasSum (hf : Continuous f) (hp : Periodic f)
    (hs : Summable fun k => ‖fourier f k‖) (hg : Continuous g) (k : Mode) :
    HasSum (fun p => fourier f p * fourier g (k - p))
      (fourier (fun x => f x * g x) k) := by
  let F := fun (p : Mode) (x : Point) => fourier f p * ((g x : ℂ) * Shift.phase (k - p) x)
  have hi (p : Mode) : IntegrableOn (F p) cell :=
    (continuous_const.mul ((Complex.continuous_ofReal.comp hg).mul
      (Shift.continuous_phase _))).continuousOn.integrableOn_compact isCompact_Icc
  have hnorm (p : Mode) (x : Point) : ‖F p x‖ = ‖fourier f p‖ * ‖g x‖ := by
    simp [F, Shift.phase, Complex.norm_exp]
  have hsum : Summable fun p => ∫ x in cell, ‖F p x‖ := by
    simp_rw [hnorm, integral_const_mul]
    exact hs.mul_right _
  have hterm (p : Mode) (x : Point) :
      F p x = fourier f p * basis p x * ((g x : ℂ) * Shift.phase k x) := by
    have he : Shift.phase (k - p) x = basis p x * Shift.phase k x := by
      rw [basis_eq, Constant.phase_add, sub_eq_add_neg, add_comm]
    unfold F
    rw [he]
    ring
  have he (x : Point) : (∑' p, F p x) = ((f x * g x : ℝ) : ℂ) * Shift.phase k x := by
    simp_rw [hterm, tsum_mul_right]
    change series (fourier f) x * _ = _
    rw [← realSeries_eq (fourier_symmetric _), inversion hf hp hs, Complex.ofReal_mul, mul_assoc]
  have h := (hasSum_integral_of_summable_integral_norm hi hsum).const_smul
    (((2 * π)^2)⁻¹ : ℝ)
  simp_rw [he] at h
  refine h.congr_fun ?_
  intro p
  change fourier f p * (((2 * π)^2)⁻¹ • (∫ x in cell, (g x : ℂ) * Shift.phase (k - p) x)) = _
  rw [mul_smul_comm, ← integral_const_mul]

theorem transport_hasSum (hu : α ≤ 2) (hg : ContDiff ℝ 1 g) (hgp : Periodic g)
    (hv : Continuous v) (hp : Periodic v) (hl : VelocityLaw α f v)
    (hm : Summable fun k => Decay.weight k * ‖fourier f k‖) (k : Mode) :
    HasSum (fun p => rhsTerm α (fourier f) (fourier g) p (k-p))
      (fourier (fun x => -(fderiv ℝ g x (v x))) k) := by
  have h₁ : Summable fun k => ‖fourier (fun x => (v x).1) k‖ := by
    simpa only [(fun k => (hl k).1),coeff,west,Complex.ofReal_neg,Complex.ofReal_intCast]
      using coeff_summable hu hm west_bound
  have h₂ : Summable fun k => ‖fourier (fun x => (v x).2) k‖ := by
    simpa only [(fun k => (hl k).2),coeff,north,Complex.ofReal_intCast]
      using coeff_summable hu hm north_bound
  have d₁ := (hg.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := ((1,0) : Point)))
  have d₂ := (hg.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := ((0,1) : Point)))
  simp_rw [fun x => EnergyUnique.gradient_components (fderiv ℝ g x) (v x)]
  rw [Interaction.fourier_neg, FourierDeriv.fourier_add
    (f := fun x => (v x).1 * fderiv ℝ g x (1,0))
    (g := fun x => (v x).2 * fderiv ℝ g x (0,1))
    (hv.fst.mul d₁) (hv.snd.mul d₂)]
  refine ((product_hasSum hv.fst (fun x n => congrArg Prod.fst (hp x n)) h₁ d₁ k).add
    (product_hasSum hv.snd (fun x n => congrArg Prod.snd (hp x n)) h₂ d₂ k)).neg.congr_fun ?_
  intro p
  rw [(hl p).1, (hl p).2, FourierDeriv.fourier_fst hg hgp, FourierDeriv.fourier_snd hg hgp]
  unfold rhsTerm wedge
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem smooth_of_moments (hf : Continuous f) (hp : Periodic f)
    (hm : Moments (fourier f)) : SmoothPeriodic f := by
  have h := realSeries_smooth hm
  rw [inversion hf hp hm.summable] at h
  exact ⟨h,hp⟩

end GsqgSingular.FirstProfile
