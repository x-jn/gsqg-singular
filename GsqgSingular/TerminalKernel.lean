/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TerminalFourier

@[expose] public section

/-!
# The terminal observable as a full-plane integral

The normalized symmetric second difference represents the periodic
fractional Laplacian at every point. At a global maximum the one-sided
deficit is absolutely integrable and gives the same value.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology ENNReal

namespace GsqgSingular.Terminal
open Synthesis

variable {α : ℝ} {f : Field}

/-- The factor one half normalizes the symmetric second difference. -/
def density (α : ℝ) (f : Field) (x z : Point) : ℝ :=
  PV.radius z ^ (-2 - α) * (f x - (f (x + z) + f (x - z)) / 2)

/-- The base point of this one-sided deficit is zero. -/
def deficit (α : ℝ) (f : Field) (z : Point) : ℝ :=
  PV.radius z ^ (-2 - α) * (f 0 - f z)

theorem density_measurable (α : ℝ) (hf : SmoothPeriodic f) (x : Point) :
    Measurable (density α f x) := by
  have hc : Continuous (fun z => f x - (f (x + z) + f (x - z)) / 2) := by
    have h := hf.1.continuous
    exact continuous_const.sub (((h.comp (continuous_const.add continuous_id)).add
      (h.comp (continuous_const.sub continuous_id))).div_const 2)
  exact (PV.radius_continuous.measurable.pow_const _).mul hc.measurable

theorem basis_symmetric (k : Mode) (x : Point) (z : ℂ) :
    (basis k (x + PV.coord z) + basis k (x - PV.coord z)) / 2 =
      basis k x * (Real.cos (PV.pair (PV.vec k) z) : ℂ) := by
  have h : Constant.angle k (PV.coord z) = PV.pair (PV.vec k) z := rfl
  simp only [basis, Function.comp_apply, character, map_add, map_neg, h, Complex.ofReal_add,
    Complex.ofReal_neg, sub_eq_add_neg, add_mul, Complex.exp_add, Complex.ofReal_cos, Complex.cos]
  ring

def term (α : ℝ) (f : Field) (x : Point) (k : Mode) (z : ℂ) : ℝ :=
  (fourier f k * basis k x).re * PV.phaseDefect α (PV.vec k) z

theorem density_hasSum (α : ℝ) (hf : SmoothPeriodic f) (x : Point) (z : ℂ) :
    HasSum (fun k => term α f x k z) (density α f x (PV.coord z)) := by
  have h : HasSum (fun k => fourier f k * basis k x *
      (PV.phaseDefect α (PV.vec k) z : ℂ)) (density α f x (PV.coord z) : ℂ) := by
    rw [density, PV.radius_coord]
    push_cast
    refine (((PV.inversion_hasSum hf x).sub (((PV.inversion_hasSum hf (x + PV.coord z)).add
      (PV.inversion_hasSum hf (x - PV.coord z))).div_const 2)).mul_left
      (PV.radial α z : ℂ)).congr_fun ?_
    intro k
    rw [PV.phaseDefect, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
    rw [← mul_add, mul_div_assoc, basis_symmetric k x z]
    ring
  simpa only [term, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re,
    mul_zero, sub_zero] using Complex.hasSum_re h

theorem term_integrable (ha : 1 < α) (hb : α < 2) (f : Field) (x : Point) (k : Mode) :
    Integrable (term α f x k) :=
  (PV.phaseDefect_integrable ha hb _).const_mul _

theorem phase_integral (ha : 1 < α) (k : Mode) :
    (∫ z : ℂ, PV.phaseDefect α (PV.vec k) z) = PV.normal α * freq k ^ α := by
  rw [PV.phaseDefect_integral ha, freq_rpow]
  rfl

theorem term_integral (ha : 1 < α) (f : Field) (x : Point) (k : Mode) :
    (∫ z : ℂ, term α f x k z) = PV.normal α * (spectral α f k * basis k x).re := by
  unfold term
  rw [integral_const_mul, phase_integral ha, spectral, mul_assoc, Complex.re_ofReal_mul]
  ring

theorem term_summable (ha : 1 < α) (hb : α < 2) (hf : SmoothPeriodic f) (x : Point) :
    Summable fun k => ∫ z : ℂ, ‖term α f x k z‖ := by
  refine ((Wiener.summable ha hb.le hf).mul_left (PV.normal α)).of_nonneg_of_le
    (fun k => integral_nonneg fun _ => norm_nonneg _) fun k => ?_
  simp only [term, norm_mul, Real.norm_eq_abs, abs_of_nonneg (PV.phaseDefect_nonneg _ _ _)]
  rw [integral_const_mul, phase_integral ha]
  have h := Complex.abs_re_le_norm (fourier f k * basis k x)
  rw [norm_mul, basis_norm, mul_one] at h
  refine (mul_le_mul_of_nonneg_right h (mul_nonneg (PV.normal_pos ha hb).le
    (Wiener.power_nonneg α k))).trans_eq ?_
  ring

theorem density_integrable (ha : 1 < α) (hb : α < 2) (hf : SmoothPeriodic f) (x : Point) :
    Integrable (density α f x) := by
  apply (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
    Complex.measurableEquivRealProd.measurableEmbedding).mp
  change Integrable (fun z : ℂ => density α f x (PV.coord z))
  have hi := term_integrable ha hb f x
  have hs := term_summable ha hb hf x
  refine ⟨((density_measurable α hf x).comp
    Complex.measurableEquivRealProd.measurable).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have h (z : ℂ) : ‖density α f x (PV.coord z)‖ₑ ≤ ∑' k, ‖term α f x k z‖ₑ := by
    rw [← (density_hasSum α hf x z).tsum_eq]
    exact eNorm_tsum_le_tsum_eNorm
  refine (lintegral_mono h).trans_lt ?_
  rw [lintegral_tsum (fun k => (hi k).aestronglyMeasurable.eNorm)]
  have he (k : Mode) := ofReal_integral_norm_eq_lintegral_eNorm (hi k)
  simp_rw [← he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => norm_nonneg _) hs]
  exact ENNReal.ofReal_lt_top

theorem density_integral (ha : 1 < α) (hb : α < 2) (hf : SmoothPeriodic f) (x : Point) :
    (∫ z : Point, density α f x z) = PV.normal α * fractional α f x := by
  rw [← Complex.volume_preserving_equiv_real_prod.integral_comp' (density α f x)]
  change (∫ z : ℂ, density α f x (PV.coord z)) = _
  have hi := term_integrable ha hb f x
  have hs := term_summable ha hb hf x
  have h (z : ℂ) := (density_hasSum α hf x z).tsum_eq
  simp_rw [← h,
    ← integral_tsum_of_summable_integral_norm hi hs, term_integral ha, tsum_mul_left]
  rw [(Complex.hasSum_re (fractional_hasSum ha hb.le hf x)).tsum_eq, Complex.ofReal_re]

theorem Z_integral (ha : 1 < α) (hb : α < 2) (hf : SmoothPeriodic f) :
    Z α f = (∫ z : Point, PV.radius z ^ (-2 - α) *
      (f 0 - (f z + f (-z)) / 2)) / PV.normal α := by
  apply (eq_div_iff (PV.normal_pos ha hb).ne').mpr
  rw [Z, mul_comm, ← density_integral ha hb hf]
  simp only [density, zero_add, zero_sub]

theorem deficit_nonneg (α : ℝ) (hm : ∀ x, f x ≤ f 0) (z : Point) : 0 ≤ deficit α f z :=
  mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (sub_nonneg.mpr (hm z))

theorem density_zero (α : ℝ) (f : Field) (z : Point) :
    2 * density α f 0 z = deficit α f z + deficit α f (-z) := by
  rw [density, zero_add, zero_sub, deficit, deficit, PV.radius_neg]
  ring

theorem deficit_integrable (ha : 1 < α) (hb : α < 2) (hf : SmoothPeriodic f)
    (hm : ∀ x, f x ≤ f 0) : Integrable (deficit α f) := by
  have hmeas : Measurable (deficit α f) :=
    (PV.radius_continuous.measurable.pow_const _).mul
      (measurable_const.sub hf.1.continuous.measurable)
  refine ((density_integrable ha hb hf 0).const_mul 2).mono'
    hmeas.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (deficit_nonneg α hm z), density_zero]
  exact le_add_of_nonneg_right (deficit_nonneg α hm _)

theorem neg_preserving : MeasurePreserving Neg.neg (volume : Measure Point) volume := by
  rw [Measure.volume_eq_prod]
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
    (Measure.measurePreserving_neg (volume : Measure ℝ))

theorem deficit_integral_neg (α : ℝ) (f : Field) :
    (∫ z : Point, deficit α f (-z)) = ∫ z : Point, deficit α f z :=
  neg_preserving.integral_comp measurableEmbedding_neg (deficit α f)

theorem deficit_integral (ha : 1 < α) (hb : α < 2) (hf : SmoothPeriodic f)
    (hm : ∀ x, f x ≤ f 0) :
    (∫ z : Point, deficit α f z) = PV.normal α * Z α f := by
  have hi := deficit_integrable ha hb hf hm
  have hi' : Integrable (fun z : Point => deficit α f (-z)) :=
    (neg_preserving.integrable_comp_emb measurableEmbedding_neg).mpr hi
  have h := integral_congr_ae (μ := volume) (Eventually.of_forall (density_zero α f))
  rw [integral_const_mul, density_integral ha hb hf, integral_add hi hi',
    deficit_integral_neg] at h
  unfold Z
  linarith

theorem Z_at_maximum (ha : 1 < α) (hb : α < 2) (hf : SmoothPeriodic f)
    (hm : ∀ x, f x ≤ f 0) :
    Z α f = (∫ z : Point, PV.radius z ^ (-2 - α) * (f 0 - f (-z))) / PV.normal α := by
  apply (eq_div_iff (PV.normal_pos ha hb).ne').mpr
  rw [mul_comm, ← deficit_integral ha hb hf hm, ← deficit_integral_neg]
  simp only [deficit, PV.radius_neg]

theorem Z_nonneg (ha : 1 < α) (hb : α < 2) (hf : SmoothPeriodic f)
    (hm : ∀ x, f x ≤ f 0) : 0 ≤ Z α f := by
  have h : 0 ≤ ∫ z : Point, deficit α f z := integral_nonneg (fun z => deficit_nonneg α hm z)
  rw [deficit_integral ha hb hf hm] at h
  exact nonneg_of_mul_nonneg_right h (PV.normal_pos ha hb)

end GsqgSingular.Terminal
