/- Jianuo Xu, 2026. CC BY 4.0. The compensated kernel and one-dimensional
   integration by parts follow GsqgSingular.PVCommutator, with separate
   integrability on lines in place of compact support. -/
module

public import GsqgSingular.GraphLevelConvolution
public import GsqgSingular.RieszNormalization

@[expose] public section

/-!
# Principal values on the infinite strip

At infinity the product of the potential and the compensated test function
need not be integrable on the plane. It is integrable on almost every
coordinate line because α > 1. Only the two terms containing derivatives
are passed through Fubini.
-/

noncomputable section

namespace GsqgSingular.GraphLevel.Principal

open Set Filter MeasureTheory PV PV.Convolution GlobalEnergy
open scoped ContDiff Topology

variable {α C B : ℝ} {f K χ U V : Field}

theorem compensation (hK : Bound K 1 C) (hf : ContDiff ℝ 1 f)
    (hv : ∀ z, f z ∈ Icc (0:ℝ) 1) (hd : ∀ z, ‖fderiv ℝ f z‖ ≤ B)
    (x : Point) : Integrable (fun z => K z * (f (x-z) - f x)) := by
  have hm : Continuous (fun z => f (x-z)) := hf.continuous.comp
    (continuous_const.sub continuous_id)
  refine (hK.integrable.mul_const (max B 1)).mono'
    (hK.measurable.aestronglyMeasurable.mul (hm.sub continuous_const).aestronglyMeasurable)
    (Eventually.of_forall fun z => ?_)
  change ‖K z * (f (x-z) - f x)‖ ≤ envelope 1 K z * max B 1
  rw [norm_mul,Real.norm_eq_abs (K z),envelope,mul_assoc,modulus,div_one]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rcases le_total (radius z) 1 with h | h
  · have ht := (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => hf.differentiable one_ne_zero y) (fun y _ => hd y)
      (mem_univ (x-z)) (mem_univ x)
    rw [sub_sub_cancel,norm_sub_rev] at ht
    rw [min_eq_left h,mul_comm]
    exact ht.trans (mul_le_mul (le_max_left _ _) (norm_le_radius z)
      (norm_nonneg _) (zero_le_one.trans (le_max_right _ _)))
  · rw [min_eq_right h,one_mul,Real.norm_eq_abs]
    exact (abs_le.mpr ⟨by linarith [(hv x).2,(hv (x-z)).1],
      by linarith [(hv x).1,(hv (x-z)).2]⟩ : |f (x-z) - f x| ≤ 1).trans (le_max_right _ _)

theorem green_eq_potential (ha : 1 < α) (hb : α < 2) (q : Point) :
    green α q = GraphKernel.potential α (GraphKernel.greenConstant α) q.1 q.2 := by
  have hα : α ≠ 0 := (zero_lt_one.trans ha).ne'
  rw [green,Riesz.coefficient_eq ha hb,show -(-α * GraphKernel.greenConstant α / α) =
    GraphKernel.greenConstant α by field_simp]
  rfl

/-- Coordinate lines parallel to the i-th axis, away from the origin. -/
def line (i : Bool) (r t : ℝ) : Point := if i then (r,t) else (t,r)

theorem line_ne (i : Bool) {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    line i r t ≠ 0 := by
  cases i
  · exact fun h => hr (congrArg Prod.snd h)
  · exact fun h => hr (congrArg Prod.fst h)

theorem line_deriv (i : Bool) (r t : ℝ) : HasDerivAt (line i r) (axis i) t := by
  cases i
  · exact (hasDerivAt_id' t).prodMk (hasDerivAt_const t r)
  · exact (hasDerivAt_const t r).prodMk (hasDerivAt_id' t)

theorem line_green (ha : 1 < α) (i : Bool) {r : ℝ} (hr : r ≠ 0) :
    Integrable (fun t => green α (line i r t)) := by
  refine ((GraphKernel.horizontal_majorant ha hr).1.const_mul
    (-(PV.coefficient α / α))).congr (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [green_eq]
  cases i <;> simp [GraphKernel.majorant,line,radius,sqLen,add_comm]

theorem line_product (ha : 1 < α) (hχ : Continuous χ) (hb : ∀ z, |χ z| ≤ 1)
    (hV : Continuous V) (hv : ∀ z, |V z| ≤ 1)
    (i : Bool) {r : ℝ} (hr : r ≠ 0) :
    Integrable (fun t => (χ * green α) (line i r t) * V (line i r t)) := by
  have hc : Continuous (line i r) := continuous_iff_continuousAt.mpr
    (fun t => (line_deriv i r t).continuousAt)
  have hg := line_green ha i hr
  refine hg.mono ((hχ.comp hc).aestronglyMeasurable.mul hg.aestronglyMeasurable
    |>.mul (hV.comp hc).aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
  simp only [Pi.mul_apply,norm_mul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (by positivity) (hv _)).trans
    (mul_le_of_le_one_left (abs_nonneg _) (hb _))

private theorem line_ibp (hU : ∀ z, z ≠ 0 → DifferentiableAt ℝ U z)
    (hV : Differentiable ℝ V) (i : Bool) {r : ℝ} (hr : r ≠ 0)
    (h₁ : Integrable (fun t => U (line i r t) * fderiv ℝ V (line i r t) (axis i)))
    (h₂ : Integrable (fun t => fderiv ℝ U (line i r t) (axis i) * V (line i r t)))
    (h₃ : Integrable (fun t => U (line i r t) * V (line i r t))) :
    (∫ t, U (line i r t) * fderiv ℝ V (line i r t) (axis i)) =
      - ∫ t, fderiv ℝ U (line i r t) (axis i) * V (line i r t) :=
  integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := U ∘ line i r) (v := V ∘ line i r)
    (u' := fun t => fderiv ℝ U (line i r t) (axis i))
    (v' := fun t => fderiv ℝ V (line i r t) (axis i))
    (fun t _ => (hU _ (line_ne i hr t)).hasFDerivAt.comp_hasDerivAt t (line_deriv i r t))
    (fun t _ => (hV _).hasFDerivAt.comp_hasDerivAt t (line_deriv i r t)) h₁ h₂ h₃

theorem plane_ibp (hU : ∀ z, z ≠ 0 → DifferentiableAt ℝ U z)
    (hV : Differentiable ℝ V) (i : Bool)
    (h₁ : Integrable (fun z => U z * fderiv ℝ V z (axis i)))
    (h₂ : Integrable (fun z => fderiv ℝ U z (axis i) * V z))
    (h₃ : ∀ r : ℝ, r ≠ 0 → Integrable (fun t => U (line i r t) * V (line i r t))) :
    (∫ z, U z * fderiv ℝ V z (axis i)) = - ∫ z, fderiv ℝ U z (axis i) * V z := by
  rw [Measure.volume_eq_prod] at h₁ h₂ ⊢
  cases i
  · rw [integral_prod_symm _ h₁,integral_prod_symm _ h₂,← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [h₁.prod_left_ae,h₂.prod_left_ae,(volume : Measure ℝ).ae_ne 0]
      with r hi hj hr
    exact line_ibp hU hV false hr hi hj (h₃ r hr)
  · rw [integral_prod _ h₁,integral_prod _ h₂,← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [h₁.prod_right_ae,h₂.prod_right_ae,(volume : Measure ℝ).ae_ne 0]
      with r hi hj hr
    exact line_ibp hU hV true hr hi hj (h₃ r hr)

end GsqgSingular.GraphLevel.Principal
