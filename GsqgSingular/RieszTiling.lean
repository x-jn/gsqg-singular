/- Jianuo Xu. CC BY 4.0. The periodization lemmas and angular phase
   calculation adapt Gsqg/HeatVelocity.lean and Gsqg/HeatKernel.lean
   by Jianuo Xu, x-jn/gsqg-blowup, commit
   5315524442723829cee65b04dccfa85617ac1f0a. -/
module

public import GsqgSingular.FlowTorus
public import GsqgSingular.Shift

@[expose] public section

/-!
# Integrable images of a planar potential

The cell uses ordinary area. Absolute summability holds almost everywhere
and local integrability holds even at points on the edges of the cell.
-/

noncomputable section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
namespace GsqgSingular.Riesz

variable {g : Field}

local instance planeHaar : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

theorem phase_norm (k : Mode) (z : Point) : ‖Shift.phase k z‖ = 1 := by
  simp [Shift.phase,Complex.norm_exp]

theorem phase_periodic (k : Mode) : Periodic (Shift.phase k) := by
  intro z j
  unfold Shift.phase
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨-(k.1*j.1+k.2*j.2), ?_⟩
  simp only [lattice,Prod.fst_add,Prod.snd_add]
  push_cast
  ring

def images (g : Field) (z : Point) : ℝ := ∑' j : Mode, g (z + lattice j)

theorem images_measurable (hm : Measurable g) : Measurable (images g) :=
  Measurable.tsum fun _ => hm.comp (measurable_id.add measurable_const)

theorem images_periodic (g : Field) : Periodic (images g) := by
  intro x j
  have he (l : Mode) : lattice (j+l) = lattice j + lattice l := by
    ext <;> simp [lattice,mul_add]
  unfold images
  simpa only [Equiv.coe_addLeft,he,add_assoc] using
    (Equiv.addLeft j).tsum_eq (fun l => g (x + lattice l))

private theorem norm_images (hi : Integrable g) :
    (∫⁻ z in cell, ∑' j : Mode, ‖g (z+lattice j)‖ₑ) < ∞ := by
  have hs := (FlowTorus.Tiling.unfold_integral hi).1
  have hF (j : Mode) : IntegrableOn (fun z => g (z+lattice j)) cell :=
    (hi.comp_add_right (lattice j)).integrableOn
  have he (j : Mode) :
      (∫⁻ z in cell, ‖g (z+lattice j)‖ₑ) = ‖∫ z in cell, ‖g (z+lattice j)‖‖ₑ := by
    dsimp [eNorm]
    rw [lintegral_coe_eq_integral _ (hF j).norm,ENNReal.coe_nnreal_eq,coe_nnNorm,
      Real.norm_of_nonneg (integral_nonneg fun z => abs_nonneg (g (z+lattice j)))]
    simp only [coe_nnNorm,Real.norm_eq_abs]
  rw [lintegral_tsum (fun j => (hF j).aestronglyMeasurable.eNorm),funext he]
  exact lt_top_iff_ne_top.mpr (ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hs.abs))

theorem images_summable (hi : Integrable g) :
    ∀ᵐ z ∂volume.restrict cell, Summable (fun j : Mode => ‖g (z+lattice j)‖) := by
  have hm (j : Mode) : AEMeasurable (fun z => ‖g (z+lattice j)‖ₑ) (volume.restrict cell) :=
    (hi.comp_add_right (lattice j)).aestronglyMeasurable.restrict.eNorm
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) (norm_images hi).ne] with z hz
  exact tsum_eNorm_ne_top_iff_summable_norm.mp hz.ne

theorem images_integrable (hm : Measurable g) (hi : Integrable g) :
    IntegrableOn (images g) cell :=
  ⟨(images_measurable hm).aestronglyMeasurable,
    lt_of_le_of_lt (lintegral_mono fun _ => eNorm_tsum_le_tsum_eNorm) (norm_images hi)⟩

theorem images_locallyIntegrable (hm : Measurable g) (hi : Integrable g) :
    LocallyIntegrable (images g) volume := by
  intro x
  have hc : cell ∈ 𝓝 (0 : Point) := by
    rw [cell,← Icc_prod_Icc]
    have h := Icc_mem_nhds (neg_lt_zero.mpr pi_pos) pi_pos
    exact prod_mem_nhds h h
  refine ⟨(· + x) '' cell,?_,?_⟩
  · have ht : Tendsto (fun y : Point => y-x) (𝓝 x) (𝓝 0) := by
      simpa using (tendsto_id (α:=Point) (x:=𝓝 x)).sub_const x
    exact (ht.eventually hc).mono fun y hy => ⟨y-x,hy,sub_add_cancel y x⟩
  · rw [(measurePreserving_add_right volume x).integrableOn_image (measurableEmbedding_addRight _)]
    have he : images g ∘ (· + x) = images (fun y => g (y+x)) := by
      ext1 y
      simp only [Function.comp_apply,images,add_right_comm y x]
    rw [he]
    exact images_integrable (hm.comp (measurable_id.add measurable_const)) (hi.comp_add_right x)

theorem phase_integrable (hi : Integrable g) (k : Mode) :
    Integrable (fun z => (g z:ℂ) * Shift.phase k z) := by
  refine hi.norm.mono' (hi.ofReal.aestronglyMeasurable.mul
    (Shift.continuous_phase k).aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
  simp [phase_norm]

theorem images_transform (hi : Integrable g) (k : Mode) :
    (∫ z in cell, (images g z:ℂ) * Shift.phase k z) =
      ∫ z, (g z:ℂ) * Shift.phase k z := by
  rw [← (FlowTorus.Tiling.unfold_integral (phase_integrable hi k)).2]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [phase_periodic k z,images,Complex.ofReal_tsum,tsum_mul_right]

end GsqgSingular.Riesz
