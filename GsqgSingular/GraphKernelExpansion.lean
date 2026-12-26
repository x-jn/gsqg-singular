/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphKernelTaylor
public import GsqgSingular.GraphLevelRestriction

@[expose] public section

/-!
# Taylor series for the original graph potential

Here the two-dimensional integral is identified with the level-set
potential in the original variables. The same displacement and the same
normalization are used for all finite cutoffs and the full-plane kernel.
-/

noncomputable section
open MeasureTheory Set Filter

namespace GsqgSingular.GraphKernel

variable {α c Q B L y : ℝ} {E : Set ℝ} {χ p : ℝ → ℝ} {Δ : Point → ℝ}
    {x : Point} {f : Field} {ω : ℝ} {K : ℝ → ℝ → ℝ}

def displacement (ω : ℝ) (f : Field) (x z : Point) :=
  f x - f (x.1-ω*z.1,x.2-z.2)

theorem displacement_measurable (ω : ℝ) (hf : Measurable f) (x : Point) :
    Measurable (displacement ω f x) :=
  measurable_const.sub (hf.comp (f := fun z : Point => (x.1-ω*z.1,x.2-z.2)) (by fun_prop))

theorem displacement_zero (ω : ℝ) (x : Point) : displacement ω 0 x = 0 := by
  ext z
  simp [displacement]

theorem small_zero (E : Set ℝ) (y : ℝ) : Small E y 0 0 0 := by
  exact ⟨le_rfl, le_rfl, by norm_num, by simp, by simp⟩

/-- The displacement formula only uses primitives inside a fixed height
range, with no use of the exceptional horizontal section. -/
def Agrees (K : ℝ → ℝ → ℝ) (α c : ℝ) (χ : ℝ → ℝ) : Prop :=
  ∀ r ≠ 0, ∀ v, |v| ≤ 4 → primitive K r v = χ r * primitive (potential α c) r v

theorem agrees_full (α c : ℝ) : Agrees (potential α c) α c (fun _ => 1) :=
  fun _ _ _ _ => (one_mul _).symm

theorem agrees_cutoff (α c : ℝ) {ρ : ℝ → ℝ} {d : ℝ}
    (hρ : ∀ t, |t| ≤ 1/2 → ρ t = 1) (hd : 8 ≤ d) :
    Agrees (cutoff ρ d α c) α c (fun r => ρ (r/d)) :=
  fun _ hr _ hv => (cutoff_primitive α c hr hρ hd hv).2

def graphDensity (α c : ℝ) (χ p : ℝ → ℝ) (y : ℝ) (Δ : Point → ℝ) (z : Point) :=
  -(p (y-z.2) * χ z.1) * primitive (potential α c) z.1 (z.2+Δ z)

theorem Small.height (h : Small E y B L Δ) (hB : B ≤ 1) (hE : ∀ t ∈ E, |y-t| ≤ 3)
    {z : Point} (hz : y-z.2 ∈ E) : |z.2+Δ z| ≤ 4 := by
  have hv : |z.2| ≤ 3 := by simpa only [sub_sub_cancel] using hE _ hz
  exact (abs_add_le _ _).trans (by linarith [h.bound z hz])

/-- Integrability includes the value of the graph potential at zero
displacement. The vertical integral is not split into nonintegrable pieces. -/
theorem graphDensity_integrable (ha : 1 < α) (hb : α < 2) (c : ℝ)
    (hχ : Measurable χ) (hχb : ∀ r, |χ r| ≤ 1)
    (hp : Continuous p) (hpb : ∀ t, |p t| ≤ Q) (hs : ∀ t ∉ E, p t = 0)
    (hE : ∀ t ∈ E, |y-t| ≤ 3) (hΔ : Measurable Δ)
    (h : Small E y B L Δ) (hB : B ≤ 1) :
    Integrable (graphDensity α c χ p y Δ) strip := by
  have hQ := (abs_nonneg _).trans (hpb 0)
  have hm : Measurable (graphDensity α c χ p y Δ) :=
    (((hp.measurable.comp (measurable_const.sub measurable_snd)).mul
      (hχ.comp measurable_fst)).neg).mul
      ((GraphLevel.full_kernel ha hb c).measurable_primitive.comp
        (measurable_fst.prodMk (measurable_snd.add hΔ)))
  have hi : Integrable (fun z : Point => Q * ∫ v in Icc (-4:ℝ) 4,
      |potential α c z.1 v|) strip := ((potential_integrable_slice ha hb c 4).const_mul Q).comp_fst _
  refine hi.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_axis 3] with z hz
  rw [graphDensity, Real.norm_eq_abs, abs_mul, abs_neg, abs_mul]
  by_cases he : y-z.2 ∈ E
  · refine mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) (hχb _)).trans (hpb _))
      ?_ (abs_nonneg _) hQ
    rw [primitive, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
    have hg : IntegrableOn (potential α c z.1) (Icc (-4:ℝ) 4) :=
      (potential_continuous α c hz).integrableOn_Icc
    exact integral_mono_measure
      (Measure.restrict_mono_set _ (uIoc_subset_uIcc.trans
        (uIcc_subset_Icc (by norm_num : (0 : ℝ) ∈ Icc (-4:ℝ) 4)
          (abs_le.mp (h.height hB hE he)))))
      (Eventually.of_forall fun _ => norm_nonneg _) hg.norm
  · rw [hs _ he, abs_zero, zero_mul, zero_mul]
    exact mul_nonneg hQ (integral_nonneg fun _ => abs_nonneg _)

theorem graphPotential_eq_integral (hK : Agrees K α c χ)
    (hs : ∀ t ∉ E, p t = 0) (hE : ∀ t ∈ E, |x.2-t| ≤ 3)
    (h : Small E x.2 B L (displacement ω f x)) (hB : B ≤ 1)
    (hi : Integrable (graphDensity α c χ p x.2 (displacement ω f x)) strip) :
    GraphLevel.graphPotential K ω p f x =
      ∫ z, graphDensity α c χ p x.2 (displacement ω f x) z ∂strip := by
  have hs' (z : Point) (hz : graphDensity α c χ p x.2 (displacement ω f x) z ≠ 0) :
      x.2-z.2 ∈ E := by
    by_contra hn
    exact hz (by simp [graphDensity, hs _ hn])
  rw [GraphLevel.graphPotential, physical_coordinates hi hs' hE, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [(Set.countable_singleton (0:ℝ)).ae_notMem volume] with r hr
  change r ≠ 0 at hr
  rw [← integral_neg]
  have hzero (t : ℝ) (ht : t ∉ E) :
      -(p t * primitive K r (GraphLevel.separation ω f x (r,t))) = 0 := by simp [hs t ht]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  by_cases ht : t ∈ E
  · let z := (r,x.2-t)
    have hz : x.2-z.2 ∈ E := by simpa [z] using ht
    have he : GraphLevel.separation ω f x (r,t) = z.2 + displacement ω f x z := by
      simp [GraphLevel.separation, displacement, z]
      ring
    rw [he, hK _ hr _ (h.height hB hE hz)]
    simp only [graphDensity, z, sub_sub_cancel]
    ring
  · simp [graphDensity, hs _ ht]

/-- The increment integrated in the Taylor theorem is exactly the
difference of the original graph potentials. -/
theorem increment_integral (ha : 1 < α) (hb : α < 2) (hK : Agrees K α c χ)
    (hχ : Measurable χ) (hχb : ∀ r, |χ r| ≤ 1)
    (hp : Continuous p) (hpb : ∀ t, |p t| ≤ Q) (hs : ∀ t ∉ E, p t = 0)
    (hE : ∀ t ∈ E, |x.2-t| ≤ 3) (hf : Measurable f)
    (h : Small E x.2 B L (displacement ω f x)) (hB : B ≤ 1) :
    (∫ z, increment α c χ (fun t => (p t : ℂ)) x.2 (displacement ω f x) z ∂strip) =
      ((GraphLevel.graphPotential K ω p f x - GraphLevel.graphPotential K ω p 0 x : ℝ) : ℂ) := by
  have h₀ : Small E x.2 0 0 (displacement ω 0 x) := by
    rw [displacement_zero]
    exact small_zero _ _
  have hi := graphDensity_integrable ha hb c hχ hχb hp hpb hs hE
    (displacement_measurable _ hf _) h hB
  have hi₀ := graphDensity_integrable ha hb c hχ hχb hp hpb hs hE
    (displacement_measurable (f := 0) _ measurable_const _) h₀ zero_le_one
  rw [graphPotential_eq_integral hK hs hE h hB hi,
    graphPotential_eq_integral hK hs hE h₀ zero_le_one hi₀, ← integral_sub hi hi₀,
    ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [increment, graphDensity, displacement_zero, Pi.zero_apply, add_zero]
  push_cast
  ring

/-- The expansion (nl:exp), with term zero indexing the linear variation.
All graph differences are real, while Fourier coefficients are complex. -/
theorem graph_series (ha : 1 < α) (hb : α < 2) (hc : 0 ≤ c) (hK : Agrees K α c χ)
    (hχ : Measurable χ) (hχb : ∀ r, |χ r| ≤ 1)
    (hp : Continuous p) (hpb : ∀ t, |p t| ≤ Q) (hs : ∀ t ∉ E, p t = 0)
    (hE : ∀ t ∈ E, |x.2-t| ≤ 3) (hf : Measurable f)
    (h : Small E x.2 B L (displacement ω f x)) (hB : B ≤ 1) :
    let a := term α c χ (fun t => (p t : ℂ)) x.2 (displacement ω f x)
    let D := GraphLevel.graphPotential K ω p
    (∀ m, Integrable (a m) strip) ∧ Summable (fun m => ∫ z, ‖a m z‖ ∂strip) ∧
    HasSum (fun m => ∫ z, a m z ∂strip) ((D f x - D 0 x : ℝ) : ℂ) ∧
    ‖((D f x - D 0 x : ℝ) : ℂ) - ∫ z, a 0 z ∂strip‖ ≤
      16*c*Q*B*L*(1-4*L)⁻¹ * ∫ z, majorant α z ∂strip := by
  intro a D
  let q := fun t => (p t : ℂ)
  have hq : Continuous q := Complex.continuous_ofReal.comp hp
  have hqb : ∀ t, ‖q t‖ ≤ Q := by simpa [q] using hpb
  have hqs : ∀ t ∉ E, q t = 0 := fun t ht => by simp [q, hs _ ht]
  have hm := displacement_measurable ω hf x
  obtain ⟨hi,ht,_,hseries⟩ := integrated_series ha hb hc hχ hχb hq hqb hqs hm h
  have hrem := (nonlinear_estimate ha hb hc hχ hχb hq hqb hqs hm h).2
  have he := increment_integral ha hb hK hχ hχb hp hpb hs hE hf h hB
  change (∫ z, increment α c χ q x.2 (displacement ω f x) z ∂strip) = _ at he
  rw [he] at hseries hrem
  exact ⟨hi, ht, hseries, hrem⟩

end GsqgSingular.GraphKernel
