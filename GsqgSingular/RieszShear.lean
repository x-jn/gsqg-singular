/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszDifference
public import GsqgSingular.BandShear
public import GsqgSingular.GraphLevelProfile

@[expose] public section

/-!
# The actual shear of the frozen strip

In the horizontal zero mode one first pairs the positive and reflected
sources. This makes the averaging kernel integrable on the product
space. The multiplier identity and the vanishing of the mean follow
from Fubini and the translation difference formula.
-/

noncomputable section
open Set MeasureTheory Filter Real
namespace GsqgSingular.Riesz

variable {q ε : ℝ} {ν : Measure ℝ} {φ : ℝ → ℝ}

private theorem translated_prod [IsFiniteMeasure ν] (hq : q ∈ Ioo (0:ℝ) 1)
    {τ : ℝ → ℝ} (hm : Measurable τ) (hi : Integrable τ ν) :
    Integrable (fun z : ℝ × ℝ => diffBlock q 0 (τ z.1) z.2)
      (ν.prod (volume : Measure ℝ)) := by
  have hg : Measurable (fun z : ℝ × ℝ => diffBlock q 0 (τ z.1) z.2) :=
    ((block_measurable hq 0).comp (measurable_snd.sub (hm.comp measurable_fst))).sub
      ((block_measurable hq 0).comp measurable_snd)
  have hga := hg.aestronglyMeasurable (μ:=ν.prod (volume : Measure ℝ))
  refine (integrable_prod_iff hga).mpr ⟨Eventually.of_forall fun x =>
    (diffBlock_integrable hq (τ x)).1,?_⟩
  refine ((integrable_const (μ:=ν) (2:ℝ)).add (hi.norm.const_mul (4 * Band.L q 1 0))).mono'
    hga.norm.integral_prod_right' ?_
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact (diffBlock_integrable hq (τ x)).2

private theorem coordinate_integrable [IsFiniteMeasure ν] (p : Band.Profile ε ν) :
    Integrable (fun x : ℝ => x) ν := by
  refine (integrable_const (μ:=ν) (1+ε)).mono' measurable_id.aestronglyMeasurable ?_
  filter_upwards [p.strip] with x hx
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith only [show 1-ε ≤ x from hx.1],hx.2⟩

/-- Direct minus reflected density, exactly as in the frozen shear. -/
def pair (q z y : ℝ) : ℝ := Band.base q |y-z| - Band.base q |y+z|

theorem pair_eq (q z y : ℝ) : pair q z y = diffBlock q 0 z y - diffBlock q 0 (-z) y := by
  have he (x : ℝ) : block q 0 x = Band.base q |x| := by
    by_cases hx : x = 0 <;> simp [block,Band.G,Band.base,hx]
  simp only [pair,diffBlock,he,sub_neg_eq_add,sub_sub_sub_cancel_right]

theorem pair_integrable [IsFiniteMeasure ν] (hq : q ∈ Ioo (0:ℝ) 1)
    (p : Band.Profile ε ν) :
    Integrable (Function.uncurry (pair q)) (ν.prod (volume : Measure ℝ)) := by
  have hi := coordinate_integrable p
  refine ((translated_prod hq measurable_id hi).sub
    (translated_prod hq measurable_id.neg hi.neg)).congr ?_
  exact Eventually.of_forall fun w => (pair_eq q w.1 w.2).symm

theorem U_integrable [IsFiniteMeasure ν] (hq : q ∈ Ioo (0:ℝ) 1)
    (p : Band.Profile ε ν) : Integrable (Band.U ν q) :=
  (pair_integrable hq p).integral_prod_right

private theorem wave_integrable {μ : Measure ℝ} {g : ℝ → ℝ} (hi : Integrable g μ) (η : ℝ) :
    Integrable (fun y => wave η y * (g y:ℂ)) μ := by
  have hm : Measurable (wave η) := by unfold wave; fun_prop
  refine hi.norm.mono' (hm.aestronglyMeasurable.mul hi.ofReal.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun x => by simp only [norm_mul,wave_norm,one_mul,Complex.norm_real,le_refl]

theorem U_wave_integrable [IsFiniteMeasure ν] (hq : q ∈ Ioo (0:ℝ) 1)
    (p : Band.Profile ε ν) (η : ℝ) :
    Integrable (fun y => wave η y * (Band.U ν q y:ℂ)) :=
  wave_integrable (U_integrable hq p) η

theorem pair_transform (hq : q ∈ Ioo (0:ℝ) 1) (η z : ℝ) :
    (∫ y, wave η y * (pair q z y:ℂ)) =
      (wave η z - wave η (-z)) * (multiplier q 0 η:ℂ) := by
  simp only [pair_eq,Complex.ofReal_sub,mul_sub]
  rw [integral_sub (wave_integrable (diffBlock_integrable hq z).1 _)
    (wave_integrable (diffBlock_integrable hq (-z)).1 _),
    diffBlock_transform hq,diffBlock_transform hq]
  ring

/-- Vertical transform for every positive-strip probability density,
including the joint zero mode. -/
theorem U_transform [IsFiniteMeasure ν] (hq : q ∈ Ioo (0:ℝ) 1)
    (p : Band.Profile ε ν) (η : ℝ) :
    (∫ y, wave η y * (Band.U ν q y:ℂ)) =
      (∫ z, wave η z - wave η (-z) ∂ν) * (multiplier q 0 η:ℂ) := by
  let H := fun z y => wave η y * (pair q z y:ℂ)
  have hi : Integrable (Function.uncurry H) (ν.prod (volume : Measure ℝ)) := by
    have hp := pair_integrable hq p
    have hm : Measurable (fun w : ℝ × ℝ => wave η w.2) := by unfold wave; fun_prop
    refine hp.norm.mono' (hm.aestronglyMeasurable.mul hp.ofReal.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun x => by
      simp only [Function.uncurry,H,norm_mul,wave_norm,one_mul,Complex.norm_real,le_refl]
  calc
    _ = ∫ y, ∫ z, H z y ∂ν := by
      unfold H Band.U pair
      simp only [integral_const_mul,integral_complex_ofReal]
    _ = _ := by
      rw [← integral_integral_swap hi]
      unfold H
      simp_rw [pair_transform hq]
      rw [integral_mul_const]

theorem U_mean_zero [IsFiniteMeasure ν] (hq : q ∈ Ioo (0:ℝ) 1)
    (p : Band.Profile ε ν) : (∫ y, Band.U ν q y) = 0 := by
  simpa [wave,integral_complex_ofReal] using U_transform hq p 0

theorem signedDensity_transform (hp : Band.Bump ε φ) (η : ℝ) :
    (∫ z, wave η z - wave η (-z) ∂Band.density φ) =
      (∫ z, wave η z * (GraphLevel.signedDensity φ z:ℂ)) := by
  have h₁ := wave_integrable hp.integrable η
  have h₂ := wave_integrable hp.integrable.comp_neg η
  have hn : Integrable (fun z => wave η (-z) * ((φ z ^ 2:ℝ):ℂ)) := by
    simpa only [neg_neg] using h₂.comp_neg
  rw [Band.density,integral_withDensity_eq_integral_toReal_smul₀
    hp.integrable.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [GraphLevel.signedDensity,Complex.ofReal_sub,mul_sub,
    ENNReal.toReal_ofReal (sq_nonneg _),Complex.real_smul]
  rw [integral_sub h₁ h₂,← integral_neg_eq_self
    (fun z => wave η z * ((φ (-z)^2:ℝ):ℂ)) volume]
  simp only [neg_neg]
  rw [← integral_sub h₁ hn]
  exact integral_congr_ae (Eventually.of_forall fun z => by ring)

/-- In the graph normalization the source is precisely p = -b'. -/
theorem U_bump_transform (hq : q ∈ Ioo (0:ℝ) 1) (hp : Band.Bump ε φ) (η : ℝ) :
    (∫ y, wave η y * (Band.U (Band.density φ) q y:ℂ)) =
      (∫ y, wave η y * ((-deriv (Band.b φ) y:ℝ):ℂ)) * (multiplier q 0 η:ℂ) := by
  let _ := hp.probability
  rw [U_transform hq hp.profile,signedDensity_transform hp]
  have he : GraphLevel.signedDensity φ = fun y => -deriv (Band.b φ) y := by
    ext1 y
    rw [GraphLevel.signedDensity,(hp.b_deriv y).deriv,neg_sub]
  rw [he]

end GsqgSingular.Riesz
