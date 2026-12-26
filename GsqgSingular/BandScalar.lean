/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandDensity

@[expose] public section

/-!
# Unweighted scalar waves and the background velocity

We obtain first and second moments with respect to Lebesgue measure.
The background velocity on both components is an absolutely convergent
row integral with source the negative derivative of the strip.
-/

noncomputable section
open Set MeasureTheory Filter
namespace GsqgSingular.Band

variable {ε q R : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℂ} {ν : Measure ℝ}

private theorem sign_measurable : Measurable Real.sign := by
  unfold Real.sign
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

theorem Bump.scalarWave_integrable (h : Bump ε φ) (hε : ε ≤ 1/10)
    (hf : MemLp f 2 (both (density φ))) : Integrable (scalarWave φ f) := by
  have hp := h.probability
  have hfin : IsFiniteMeasure (both (density φ)) := by unfold both; infer_instance
  have hi := (h.graph_integrable hε).mp (hf.integrable (by norm_num))
  have hm : Measurable (fun z => (Real.sign z : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp sign_measurable
  have hb : ∀ᵐ z, ‖(Real.sign z : ℂ)‖ ≤ 1 :=
    Eventually.of_forall fun z => by rcases Real.sign_apply_eq z with h | h | h <;> simp [h]
  refine (hi.bdd_mul hm.aestronglyMeasurable hb).congr (Eventually.of_forall fun z => ?_)
  exact (h.scalarWave_eq hε f z).symm

theorem Bump.scalarWave_memLp (h : Bump ε φ) (hε : ε ≤ 1/10)
    (hf : MemLp f 2 (both (density φ))) : MemLp (scalarWave φ f) 2 := by
  have hc : Continuous (fun z => evenBump φ z ^ 2) := h.even_smooth.continuous.pow 2
  have hi := (h.graph_integrable hε).mp ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-2:ℝ)) (b := 2)).exists_bound_of_continuousOn
    hc.continuousOn
  have hb : ∀ᵐ z, ‖evenBump φ z ^ 2‖ ≤ max C 0 := by
    refine Eventually.of_forall fun z => ?_
    by_cases hz : evenBump φ z = 0
    · simpa only [hz,zero_pow (by decide : 2 ≠ 0),norm_zero] using le_max_right C 0
    have hr := (abs_lt.mp ((h.even_active hε z).mp hz)).2
    have ht : |z| < 2 := by linarith
    exact (hC z (abs_le.mp ht.le)).trans (le_max_left _ _)
  rw [memLp_two_iff_integrable_sq_norm (h.scalarWave_integrable hε hf).1]
  refine (hi.bdd_mul hc.measurable.aestronglyMeasurable hb).congr
    (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [h.scalarWave_eq hε,norm_mul,norm_smul,Real.norm_of_nonneg (sq_nonneg _),smul_eq_mul]
  rcases eq_or_ne z 0 with hz | hz
  · subst z
    simp [evenBump,h.left_zero hε le_rfl]
  rcases Real.sign_apply_eq_of_ne_zero z hz with he | he <;> simp [he] <;> ring

def shearRow (q t z : ℝ) : ℝ := base q |t-z| * Real.sign z

theorem shearRow_positive [IsProbabilityMeasure ν] (s : Scales q R ε) (p : Profile ε ν)
    {t : ℝ} (ht : t ∈ I ε) :
    Integrable (shearRow q t) (both ν) ∧ (∫ z, shearRow q t z ∂both ν) = U ν q t := by
  obtain ⟨_,hM⟩ := row_bound s p
  have h₁ := (hM t ht).1
  have h₂ := (shear_strip s p ht).1
  have he : (fun z => shearRow q t z + shearRow q t (-z)) =ᵐ[ν]
      fun z => base q |t-z| - base q (t+z) := by
    filter_upwards [p.strip] with z hz
    have hz' : 0 < z := by linarith [(s.point hz).1]
    have hr : 0 < t+z := by linarith [(s.point ht).1]
    simp [shearRow,Real.sign_neg,Real.sign_of_pos hz',abs_of_pos hr,sub_eq_add_neg]
  have hi : Integrable (shearRow q t) ν := by
    refine h₁.congr ?_
    filter_upwards [p.strip] with z hz
    simp [shearRow,Real.sign_of_pos (show 0 < z by linarith [(s.point hz).1])]
  have hi' : Integrable (fun z => shearRow q t (-z)) ν := by
    refine ((h₂.congr he.symm).sub hi).congr (Eventually.of_forall fun z => ?_)
    exact add_sub_cancel_left _ _
  have href : Integrable (shearRow q t) (ν.map (MeasurableEquiv.neg ℝ)) :=
    (integrable_map_equiv _ _).mpr hi'
  refine ⟨hi.add_measure href,?_⟩
  rw [both,integral_add_measure hi href,integral_map_equiv]
  change (∫ z, shearRow q t z ∂ν) + (∫ z, shearRow q t (-z) ∂ν) = _
  rw [← integral_add hi hi',integral_congr_ae he]
  exact (shear_strip s p ht).2.symm

theorem shearRow_full [IsProbabilityMeasure ν] (s : Scales q R ε) (p : Profile ε ν) :
    ∀ᵐ t ∂both ν, Integrable (shearRow q t) (both ν) ∧
      (∫ z, shearRow q t z ∂both ν) = U ν q t := by
  refine ae_add_measure_iff.mpr ⟨p.strip.mono fun _ ht => shearRow_positive s p ht,
    (MeasurableEquiv.neg ℝ).measurableEmbedding.ae_map_iff.mpr ?_⟩
  filter_upwards [p.strip] with t ht
  obtain ⟨hi,he⟩ := shearRow_positive s p ht
  have hs : (shearRow q (-t)) ∘ MeasurableEquiv.neg ℝ = fun z => -shearRow q t z := by
    funext z
    change shearRow q (-t) (-z) = _
    rw [shearRow,shearRow,show -t - -z = -(t-z) by ring,abs_neg,Real.sign_neg,mul_neg]
  change Integrable (shearRow q (-t)) (both ν) ∧ (∫ z, shearRow q (-t) z ∂both ν) = _
  constructor
  · rw [← both_reflect ν,integrable_map_equiv,hs]
    exact hi.neg
  rw [← both_reflect ν,integral_map_equiv]
  change (∫ z, (shearRow q (-t) ∘ MeasurableEquiv.neg ℝ) z ∂both ν) = U ν q (-t)
  rw [hs,integral_neg,he,U_odd]

end GsqgSingular.Band
