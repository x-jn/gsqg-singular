/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedLevelPower

@[expose] public section

/-!
# Integrating test functions of the velocity and its first derivatives

The local estimate off the lattice and the integrable exceptional-set
bound apply to the same velocity. They permit passage to the closed
time face in all continuous test integrands of at most linear growth.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
namespace GsqgSingular.Causal.Observed.EndMap

open StrictPeak MovingFrame

variable {α b P p M t : ℝ} {A B : ℝ → ℝ} {f z : Field} {χ : Path} {v : Velocity}

theorem velocity_continuous (o : Outcome α P f χ v z M A B) (ht : t ∈ Icc 0 P) :
    Continuous (v t) := by
  have hc : ContinuousOn (v t) univ :=
    o.velocity.1.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨ht,hx⟩)
  exact continuousOn_univ.mp hc

theorem velocity_temporal (o : Outcome α P f χ v z M A B) (x : Point) :
    ContinuousOn (fun s => v s x) (Icc 0 P) :=
  o.velocity.1.comp (continuousOn_id.prodMk continuousOn_const) (fun _ ht => ⟨ht,trivial⟩)

theorem paired {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (hb : 0 < b) (o : Outcome α P f χ v z M A B) (h : Curvature P v)
    (he : Envelope b P v) (F : Point × Point × Mat → E) (hc : Continuous F)
    {D : ℝ} (hD : 0 ≤ D)
    (hl : ∀ x ∈ cell, ∀ y H, ‖F (x,y,H)‖ ≤ D * (‖y‖ + ‖H‖)) :
    (∀ t ∈ Icc 0 P, IntegrableOn (fun x => F (x,v t x,fderiv ℝ (v t) x)) cell) ∧
    ContinuousOn (fun t => ∫ x in cell, F (x,v t x,fderiv ℝ (v t) x)) (Icc 0 P) := by
  obtain ⟨K,_,E',_,hh⟩ := moments hb he o.blowup.2.1 o.velocity.2.2.2.2.2.2.1
  let Y (t : ℝ) (x : Point) := F (x,v t x,fderiv ℝ (v t) x)
  let W (x : Point) := D * (M + momentBound b K E' 1 x)
  have hi : IntegrableOn W cell := ((integrableOn_const (C := M)
    (show volume cell ≠ ⊤ from isCompact_Icc.measure_ne_top)).add
      (momentBound_integrable hb K E' 1)).const_mul _
  have hm (s) (hs : s ∈ Icc 0 P) : AEStronglyMeasurable (Y s) (volume.restrict cell) :=
    (hc.measurable.comp (measurable_id.prodMk
      ((velocity_continuous o hs).measurable.prodMk (measurable_fderiv ℝ (v s))))).aestronglyMeasurable
  have hw (s) (hs : s ∈ Icc 0 P) : ∀ᵐ x ∂volume.restrict cell, ‖Y s x‖ ≤ W x := by
    filter_upwards [ae_restrict_mem (show MeasurableSet cell from measurableSet_Icc),
      ae_restrict_of_ae almost_nonzero] with x hx hn
    have hd := hh 1 zero_lt_one s hs x hx hn
    rw [Real.rpow_one] at hd
    exact (hl x hx _ _).trans (mul_le_mul_of_nonneg_left
      (add_le_add (o.velocity.2.2.2.2.1 s hs x) hd) hD)
  refine ⟨fun s hs => hi.mono' (hm s hs) (hw s hs),?_⟩
  intro t ht
  have ht' : ∀ᶠ s in 𝓝[Icc 0 P] t, s ∈ Icc 0 P := self_mem_nhdsWithin
  refine tendsto_integral_filter_of_dominated_convergence (F := Y) (f := Y t)
    W (ht'.mono hm) (ht'.mono hw) hi ?_
  filter_upwards [ae_restrict_mem (show MeasurableSet cell from measurableSet_Icc),
    ae_restrict_of_ae almost_nonzero] with x hx hn
  have hv := (velocity_temporal o x t ht).tendsto
  have hd := (temporal_gradient o h (off_lattice hx hn) t ht).tendsto
  exact hc.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := x)).prodMk_nhds (hv.prodMk_nhds hd))

theorem qweak {V : Point → Point} (hV : ContDiff ℝ 1 V) (hp : Periodic V)
    {φ : Field} (hφ : SmoothPeriodic φ) (L : Point →L[ℝ] ℝ) (e : Point) :
    (∫ x in cell, φ x * L (fderiv ℝ V x e) + L (V x) * fderiv ℝ φ x e) = 0 := by
  let G : Field := fun x => φ x * L (V x)
  have hφ' : ContDiff ℝ 1 φ := hφ.1.of_le (by simp)
  have hG : ContDiff ℝ 1 G := hφ'.mul (L.contDiff.comp hV)
  have hgp : Periodic G := by intro x k; unfold G; rw [hφ.2,hp]
  have hz := Parseval.directional hG hgp e 0
  simp only [Prod.fst_zero,Prod.snd_zero,Int.cast_zero,mul_zero,add_zero,zero_mul] at hz
  rw [FourierUnique.fourier_zero,Complex.ofReal_eq_zero,mean] at hz
  have he : (fun x => fderiv ℝ G x e) =
      fun x => φ x * L (fderiv ℝ V x e) + L (V x) * fderiv ℝ φ x e := by
    funext x
    have hF := (hφ.1.differentiable (by simp) x).hasFDerivAt
    have hL := L.hasFDerivAt.comp x (hV.differentiable one_ne_zero x).hasFDerivAt
    have hg : fderiv ℝ G x = _ := (hF.mul hL).fderiv
    rw [hg]
    rfl
  rw [← he]
  exact (mul_eq_zero.mp hz).resolve_left (by positivity)

theorem weak (hb : 0 < b) (o : Outcome α P f χ v z M A B) (h : Curvature P v)
    (he : Envelope b P v) (ht : t ∈ Icc 0 P)
    {φ : Field} (hφ : SmoothPeriodic φ) (L : Point →L[ℝ] ℝ) (e : Point) :
    let F := fun x => φ x * L (fderiv ℝ (v t) x e) + L (v t x) * fderiv ℝ φ x e
    IntegrableOn F cell ∧ (∫ x in cell, F x) = 0 := by
  let F := fun z : Point × Point × Mat => φ z.1 * L (z.2.2 e) + L z.2.1 * fderiv ℝ φ z.1 e
  have h₁ := hφ.1.continuous
  have h₂ := (hφ.1.continuous_fderiv (by simp)).clm_apply (continuous_const (y := e))
  have hF : Continuous F :=
    ((h₁.comp continuous_fst).mul (L.continuous.comp
      (continuous_snd.snd.clm_apply continuous_const))).add
        ((L.continuous.comp continuous_snd.fst).mul (h₂.comp continuous_fst))
  obtain ⟨C,hC⟩ := (show IsCompact cell from isCompact_Icc).exists_bound_of_continuousOn h₁.continuousOn
  obtain ⟨D,hD⟩ := (show IsCompact cell from isCompact_Icc).exists_bound_of_continuousOn h₂.continuousOn
  let K := |C| * ‖L‖ * ‖e‖ + ‖L‖ * |D|
  have hK : 0 ≤ K := by unfold K; positivity
  have hl (x : Point) (hx : x ∈ cell) (y : Point) (H : Mat) :
      ‖F (x,y,H)‖ ≤ K * (‖y‖ + ‖H‖) := by
    unfold F
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    have hu := mul_le_mul ((hC x hx).trans (le_abs_self _))
      ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (H.le_opNorm e) (norm_nonneg _)))
        (norm_nonneg _) (abs_nonneg _)
    have hw := mul_le_mul (L.le_opNorm y) ((hD x hx).trans (le_abs_self _))
      (norm_nonneg _) (by positivity)
    refine (add_le_add hu hw).trans ?_
    unfold K
    linarith only [show 0 ≤ |C| * ‖L‖ * ‖e‖ * ‖y‖ by positivity,
      show 0 ≤ ‖L‖ * |D| * ‖H‖ by positivity]
  obtain ⟨hi,hc⟩ := paired hb o h he F hF hK hl
  refine ⟨hi t ht,?_⟩
  rcases ht.2.eq_or_lt with h'|h'
  · subst t
    have ht' := (hc P (right_mem_Icc.mpr o.blowup.2.1.le)).tendsto.mono_left
      (nhdsWithin_le_of_mem (mem_of_superset (Ico_mem_nhdsLT o.blowup.2.1) Ico_subset_Icc_self))
    refine tendsto_nhds_unique ht' (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ico_mem_nhdsLT o.blowup.2.1] with s hs
    exact (qweak (velocity_regular o hs) (o.velocity.2.1 _ (Ico_subset_Icc_self hs)) hφ L e).symm
  exact qweak (velocity_regular o ⟨ht.1,h'⟩) (o.velocity.2.1 _ ht) hφ L e

end GsqgSingular.Causal.Observed.EndMap
