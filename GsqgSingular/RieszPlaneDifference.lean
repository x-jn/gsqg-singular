/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszDifference
public import GsqgSingular.RieszTiling

@[expose] public section

/-!
# An integrable difference on the whole plane

For a vertical translation, the difference has constant sign on each
horizontal line. Its L¹ norm is exactly that of the difference on the
zero horizontal block. The two axes then handle every translation.
-/

noncomputable section
open Set Filter MeasureTheory Real
namespace GsqgSingular.Riesz

variable {α x v u : ℝ}

local instance diffHaar : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

private theorem section_mass (ha : 1 < α) (hb : α < 2) (hv : v ≠ 0) :
    (∫ x, G α x v) = block (α-1) 0 v := by
  apply Complex.ofReal_injective
  simpa [wave,block,integral_complex_ofReal] using horizontal ha hb 0 hv

private theorem section_mono (ha : 1 < α) (hb : α < 2) (hv : v ≠ 0) (h : |v| ≤ |u|) (x : ℝ) :
    G α x u ≤ G α x v := by
  have he := add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hv)
  have hl : x^2 + v^2 ≤ x^2 + u^2 := add_le_add le_rfl (sq_le_sq.mpr h)
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos he hl (by linarith : -α/2 ≤ 0))
    (GraphKernel.greenConstant_pos ha hb).le

private theorem section_norm_of_le (ha : 1 < α) (hb : α < 2) (hv : v ≠ 0) (h : |v| ≤ |u|) :
    (∫ x, ‖G α x v - G α x u‖) = ‖block (α-1) 0 v - block (α-1) 0 u‖ := by
  have hu := abs_pos.mp ((abs_pos.mpr hv).trans_le h)
  simp only [Real.norm_of_nonneg (sub_nonneg.mpr (section_mono ha hb hv h _))]
  rw [integral_sub (section_integrable ha hb hv) (section_integrable ha hb hu),
    section_mass ha hb hv,section_mass ha hb hu]
  have hq : α-1 ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  exact (Real.norm_of_nonneg (sub_nonneg.mpr (Band.G_anti hq _ (abs_pos.mpr hv) h))).symm

private def verticalDiff (α b : ℝ) (z : Point) := G α z.1 z.2 - G α z.1 (z.2-b)

private theorem verticalDiff_norm (ha : 1 < α) (hb : α < 2) (b : ℝ) :
    (fun y => ∫ x, ‖verticalDiff α b (x,y)‖) =ᵐ[volume]
      fun y => ‖diffBlock (α-1) 0 b y‖ := by
  filter_upwards [volume.ae_ne (0:ℝ),volume.ae_ne b] with y hy hy'
  change (∫ x, ‖G α x y - G α x (y-b)‖) = ‖block (α-1) 0 (y-b) - block (α-1) 0 y‖
  rcases le_total |y| |y-b| with h | h
  · rw [norm_sub_rev (block _ _ _)]
    exact section_norm_of_le ha hb hy h
  · simp_rw [norm_sub_rev (G _ _ y)]
    exact section_norm_of_le ha hb (sub_ne_zero.mpr hy') h

private theorem verticalDiff_integrable (ha : 1 < α) (hb : α < 2) (b : ℝ) :
    Integrable (verticalDiff α b) ∧
      (∫ z, ‖verticalDiff α b z‖) ≤ 2 + 4 * Band.L (α-1) 1 0 * |b| := by
  have hm : Measurable (verticalDiff α b) := by
    unfold verticalDiff G GraphKernel.potential
    fun_prop
  have hq : α-1 ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  obtain ⟨hi,hbnd⟩ := diffBlock_integrable hq b
  rw [Measure.volume_eq_prod]
  have hI : Integrable (verticalDiff α b) ((volume:Measure ℝ).prod volume) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr
      ⟨?_,hi.norm.congr (verticalDiff_norm ha hb b).symm⟩
    filter_upwards [volume.ae_ne (0:ℝ),volume.ae_ne b] with y hy hy'
    change Integrable (fun x => G α x y - G α x (y-b))
    have hi₁ := section_integrable ha hb hy
    have hi₂ := section_integrable ha hb (v:=y-b) (sub_ne_zero.mpr hy')
    exact hi₁.sub hi₂
  refine ⟨hI,?_⟩
  rw [integral_prod_symm _ hI.norm]
  exact (integral_congr_ae (verticalDiff_norm ha hb b)).trans_le hbnd

/-- Translation difference with the sign used to subtract the mean. -/
def planeDiff (α : ℝ) (w z : Point) : ℝ := G α z.1 z.2 - G α (z.1-w.1) (z.2-w.2)

theorem planeDiff_integrable (ha : 1 < α) (hb : α < 2) (w : Point) :
    Integrable (planeDiff α w) ∧
      (∫ z, ‖planeDiff α w z‖) ≤ 4 + 4 * Band.L (α-1) 1 0 * (|w.1|+|w.2|) := by
  obtain ⟨hi,hb₁⟩ := verticalDiff_integrable ha hb w.1
  obtain ⟨hj,hb₂⟩ := verticalDiff_integrable ha hb w.2
  let f := verticalDiff α w.1 ∘ Prod.swap
  have hf : Integrable f := by
    rw [Measure.volume_eq_prod] at hi ⊢
    exact hi.swap
  have hF : (∫ z, ‖f z‖) ≤ 2 + 4 * Band.L (α-1) 1 0 * |w.1| := by
    rw [Measure.volume_eq_prod] at hi hb₁ hf ⊢
    rw [integral_prod _ hf.norm]
    rw [integral_prod_symm _ hi.norm] at hb₁
    exact hb₁
  let u : Point := (0,w.2)
  have he : planeDiff α w = fun z => verticalDiff α w.2 z + f (z-u) := by
    have hs (x y : ℝ) : G α y x = G α x y := by rw [G_eq,G_eq,add_comm (y^2)]
    ext1 z
    change G α z.1 z.2 - G α (z.1-w.1) (z.2-w.2) = G α z.1 z.2 - G α z.1 (z.2-w.2) +
      (G α (z.2-w.2) (z.1-0) - G α (z.2-w.2) (z.1-0-w.1))
    rw [sub_zero,hs z.1 (z.2-w.2),hs (z.1-w.1) (z.2-w.2)]
    ring
  have hr := hf.comp_sub_right u
  rw [he]
  refine ⟨hj.add hr,?_⟩
  apply le_trans (integral_mono (hj.add hr).norm (hj.norm.add hr.norm)
    (fun z => norm_add_le _ _))
  change (∫ z, ‖verticalDiff α w.2 z‖ + ‖f (z-u)‖) ≤ _
  rw [integral_add hj.norm hr.norm,integral_sub_right_eq_self (fun z => ‖f z‖)]
  linarith only [hb₂,hF]

theorem planeDiff_prod (ha : 1 < α) (hb : α < 2) :
    Integrable (Function.uncurry (planeDiff α))
      ((volume.restrict cell).prod (volume : Measure Point)) := by
  have hm : Measurable (Function.uncurry (planeDiff α)) := by
    unfold Function.uncurry planeDiff G GraphKernel.potential
    fun_prop
  have hm' := hm.aestronglyMeasurable
    (μ := (volume.restrict cell).prod (volume : Measure Point))
  refine (integrable_prod_iff hm').mpr
    ⟨Eventually.of_forall fun w => (planeDiff_integrable ha hb w).1,?_⟩
  have hc : Continuous (fun w : Point => 4 + 4 * Band.L (α-1) 1 0 * (|w.1|+|w.2|)) := by fun_prop
  refine (hc.continuousOn.integrableOn_compact (show IsCompact cell from isCompact_Icc)).mono'
    hm'.norm.integral_prod_right' ?_
  exact Eventually.of_forall fun w => by
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (planeDiff_integrable ha hb w).2

end GsqgSingular.Riesz
