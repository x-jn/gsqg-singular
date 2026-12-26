/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszImageBound
public import GsqgSingular.RieszPeriodic

@[expose] public section

/-!
# Cancellation of the averaged image terms

For two points in the closed cell, the translation differences of the
bare Green function are absolutely summable at noncentral images.
The subtracted averages have sum zero by the plane difference identity.
-/

noncomputable section
open Set Filter MeasureTheory Real
namespace GsqgSingular.Riesz

variable {α : ℝ} {z y : Point}

local instance pairHaar : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

theorem plane_locallyIntegrable (ha : 1 < α) (hb : α < 2) :
    LocallyIntegrable (plane α) volume := by
  intro x
  let R := PV.radius x + 1
  have hR : 0 < R := by unfold R; linarith [PV.radius_nonneg x]
  refine ⟨PV.core R,PV.radius_continuous.continuousAt.preimage_mem_nhds
    (Iic_mem_nhds (by unfold R; linarith)),?_⟩
  refine ((PV.near_integrable hb hR).const_mul (GraphKernel.greenConstant α)).congr
    (Eventually.of_forall fun z => ?_)
  simp only [plane,G,GraphKernel.potential,GraphKernel.rpow_radius]

private theorem plane_shift (ha : 1 < α) (hb : α < 2) (z : Point) :
    IntegrableOn (fun w => plane α (z-w)) cell := by
  have hc : IsCompact ((z - ·) '' cell) :=
    (show IsCompact cell from isCompact_Icc).image (continuous_const.sub continuous_id)
  have hi := (plane_locallyIntegrable ha hb).integrableOn_isCompact hc
  exact ((volume : Measure Point).measurePreserving_sub_left z).integrableOn_image
    (measurableEmbedding_subLeft _) |>.mp hi

theorem balanced_eq (ha : 1 < α) (hb : α < 2) (z : Point) :
    balanced α z = plane α z - ((2*π)^2)⁻¹ * ∫ w in cell, plane α (z-w) := by
  have hc : IntegrableOn (fun _ : Point => plane α z) cell :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  change ((2*π)^2)⁻¹ * (∫ w in cell, plane α z - plane α (z-w)) = _
  rw [integral_sub hc (plane_shift ha hb z),setIntegral_const,cell_area,
    smul_eq_mul,mul_sub,inv_mul_cancel_left₀ (by positivity)]

/-- Difference of two unmodified images. -/
def imagePair (α : ℝ) (z y : Point) (j : Mode) : ℝ :=
  plane α (z+lattice j) - plane α (y+lattice j)

/-- Difference restricted to the other images. -/
def otherImages (α : ℝ) (z y : Point) (j : Mode) : ℝ :=
  if j = 0 then 0 else imagePair α z y j

theorem otherImages_le (ha : 1 < α) (hb : α < 2) (hz : z ∈ cell) (hy : y ∈ cell) (j : Mode) :
    ‖otherImages α z y j‖ ≤ ‖z-y‖ * imageWeight α j := by
  by_cases hj : j = 0
  · rw [otherImages,ite_eq_left hj,norm_zero]
    exact mul_nonneg (norm_nonneg _) (imageWeight_nonneg ha hb _)
  rw [otherImages,ite_eq_right hj]
  exact image_diff_le ha hb hz hy hj

theorem otherImages_summable (ha : 1 < α) (hb : α < 2) (hz : z ∈ cell) (hy : y ∈ cell) :
    Summable (otherImages α z y) :=
  ((imageWeight_summable ha).mul_left ‖z-y‖).of_norm_bounded (otherImages_le ha hb hz hy)

theorem imagePair_sum_of (hi : Summable (otherImages α z y)) :
    HasSum (imagePair α z y)
      ((plane α z-plane α y) + ∑' j, otherImages α z y j) := by
  have h₀ : HasSum (fun j : Mode => if j = 0 then plane α z-plane α y else 0)
      (plane α z-plane α y) := hasSum_ite_eq _ _
  refine (h₀.add hi.hasSum).congr_fun ?_
  intro j
  by_cases hj : j = 0
  · simp [hj,otherImages,imagePair,show lattice (0:Mode) = 0 by simp [lattice]]
  · simp [hj,otherImages]

private theorem pair_integral_zero (ha : 1 < α) (hb : α < 2) (z y : Point) :
    let F := fun w => plane α (z-w) - plane α (y-w)
    Integrable F ∧ (∫ w, F w) = 0 := by
  intro F
  have he : F = fun w => planeDiff α (z-y) (z-w) := by
    ext1 w
    change plane α (z-w) - plane α (y-w) = plane α (z-w) - plane α (z-w-(z-y))
    rw [show z-w-(z-y) = y-w by abel]
  have hz : (∫ w, planeDiff α (z-y) w) = 0 := by
    simpa [Shift.phase,integral_complex_ofReal] using planeDiff_transform ha hb (z-y) 0
  rw [he,integral_sub_left_eq_self,hz]
  exact ⟨(planeDiff_integrable ha hb _).1.comp_sub_left z,rfl⟩

private theorem tile_integrals_sum {F : Field} (hi : Integrable F) (hz : (∫ w, F w) = 0) :
    HasSum (fun j : Mode => ∫ w in cell, F (w - lattice j)) 0 := by
  have h := FlowTorus.Tiling.unfold_integral hi
  have hs := hasSum_integral_of_summable_integral_norm
    (F:=fun j : Mode => fun w => F (w+lattice j))
    (fun j => (hi.comp_add_right (lattice j)).integrableOn) h.1
  rw [h.2,hz] at hs
  refine ((Equiv.neg Mode).hasSum_iff.mpr hs).congr_fun ?_
  intro j
  simp only [Function.comp_apply,Equiv.neg_apply,show lattice (-j) = -lattice j by ext <;> simp [lattice],sub_eq_add_neg]

theorem balanced_diff_sum_of (ha : 1 < α) (hb : α < 2) (hI : Summable (otherImages α z y)) :
    HasSum (fun j => balanced α (z+lattice j) - balanced α (y+lattice j))
      ((plane α z-plane α y) + ∑' j, otherImages α z y j) := by
  let F := fun w => plane α (z-w) - plane α (y-w)
  obtain ⟨hi,h₀⟩ := pair_integral_zero ha hb z y
  have ht := (tile_integrals_sum (F:=F) hi h₀).mul_left (((2*π)^2)⁻¹)
  rw [mul_zero] at ht
  have hs := (imagePair_sum_of hI).sub ht
  rw [sub_zero] at hs
  refine hs.congr_fun fun j => ?_
  have he : (fun w => F (w-lattice j)) = fun w =>
      plane α (z+lattice j-w) - plane α (y+lattice j-w) := by
    ext1 w
    unfold F
    rw [show z-(w-lattice j) = z+lattice j-w by abel,
      show y-(w-lattice j) = y+lattice j-w by abel]
  simp only [he,imagePair,balanced_eq ha hb]
  rw [integral_sub (plane_shift ha hb _) (plane_shift ha hb _)]
  ring

theorem balanced_diff_sum (ha : 1 < α) (hb : α < 2) (hz : z ∈ cell) (hy : y ∈ cell) :
    HasSum (fun j => balanced α (z+lattice j) - balanced α (y+lattice j))
      ((plane α z-plane α y) + ∑' j, otherImages α z y j) :=
  balanced_diff_sum_of ha hb (otherImages_summable ha hb hz hy)

end GsqgSingular.Riesz
