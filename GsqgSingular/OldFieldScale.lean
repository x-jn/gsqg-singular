/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldSetup

@[expose] public section

/-!
# Physical and moving-frame kernels

The area factor, the rotated gradient and the subtracted constant are
all included explicitly. The input to the compactly supported kernel
need not be periodic after dilation.
-/

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace GsqgSingular.OldField
open Synthesis MovingFrame PV
open PV.Convolution (mask green green_eq squareVelocity squareVelocity_eq radius_smul)

variable {α δ d : ℝ} {e : Point} {f : Field}

local instance : Measure.IsAddHaarMeasure (volume : Measure Point) := by
  rw [Measure.volume_eq_prod]
  infer_instance

theorem rotation_preserving (he : dot e e = 1) :
    MeasurePreserving (rotation e) volume volume := by
  refine ⟨(rotation e).continuous.measurable,?_⟩
  have h : LinearMap.det (rotation e : Point →ₗ[ℝ] Point) = 1 := rotation_det he
  have hne : LinearMap.det (rotation e : Point →ₗ[ℝ] Point) ≠ 0 := by rw [h]; exact one_ne_zero
  have hh := Measure.map_linearMap_addHaar_eq_smul_addHaar volume hne
  rw [h,inv_one,abs_one,ENNReal.ofReal_one,one_smul] at hh
  exact hh

theorem integral_dilate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hδ : 0 < δ) (he : dot e e = 1) (g : Point → E) :
    (∫ z : Point, g ((δ • rotation e) z)) = (δ^2)⁻¹ • ∫ z : Point, g z := by
  have hi : Function.LeftInverse (transpose e) (rotation e) := transpose_rotation he
  have hm := (rotation e).continuous.measurableEmbedding hi.injective
  have hr : Module.finrank ℝ Point = 2 := by rw [Module.finrank_prod,Module.finrank_self]
  simp only [mat_smul_apply]
  rw [(rotation_preserving he).integral_comp hm (fun y => g (δ • y)),
    Measure.integral_comp_smul_of_nonneg volume g δ (hR := hδ.le), hr]

private theorem integral_rescale (hδ : 0 < δ) (he : dot e e = 1)
    {G K : Point → Point} (hG : Integrable G)
    (h : ∀ z, transpose e (G ((δ • rotation e) z)) = (δ⁻¹ * δ^(-α)) • K z) :
    δ⁻¹ • transpose e (∫ z, G z) = δ^(-α) • ∫ z, K z := by
  have hd := integral_dilate hδ he (fun z => transpose e (G z))
  simp_rw [h,integral_smul,(transpose e).integral_comp_comm hG] at hd
  have hs := congrArg (fun x : Point => δ • x) hd.symm
  simpa only [smul_smul,show δ * (δ^2)⁻¹ = δ⁻¹ by field_simp,
    ← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul] using hs

theorem rotatedGradient_dilate (hf : ContDiff ℝ 1 f) (δ : ℝ) (e x : Point) :
    rotatedGradient (f ∘ ⇑(δ • rotation e : Mat)) x =
      δ • transpose e (rotatedGradient f ((δ • rotation e) x)) := by
  let L := δ • rotation e
  let D := fderiv ℝ f (L x)
  have h := ((hf.differentiable (by simp) (L x)).hasFDerivAt.comp x L.hasFDerivAt).fderiv
  have hD (y : Point) : D y = y.1 * D (1,0) + y.2 * D (0,1) := by
    calc
      D y = D (y.1 • ((1,0) : Point) + y.2 • ((0,1) : Point)) := by
        congr 1
        ext <;> simp
      _ = _ := by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  change rotatedGradient (f ∘ L) x = δ • transpose e (rotatedGradient f (L x))
  rw [rotatedGradient,h,transpose_apply,rotatedGradient]
  change (-D (L (0,1)),D (L (1,0))) = _
  rw [hD (L (0,1)),hD (L (1,0))]
  ext <;> simp only [D,L,rotation_apply,dot,J_apply,mat_smul_apply,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem mask_dilate (hδ : 0 < δ) (he : dot e e = 1) (d : ℝ) (z : Point) :
    mask (δ*d) (transpose e) ((δ • rotation e) z) =
      mask d (ContinuousLinearMap.id ℝ Point) z := by
  simp only [mask,Function.comp_apply,mat_smul_apply,ContinuousLinearMap.id_apply,
    map_smul,transpose_rotation he,smul_smul,mul_inv_rev]
  rw [mul_left_comm δ, mul_inv_cancel₀ hδ.ne', mul_one]

theorem green_dilate (hδ : 0 < δ) (he : dot e e = 1) (α : ℝ) (z : Point) :
    green α ((δ • rotation e) z) = δ^(-α) * green α z := by
  rw [green_eq,green_eq,mat_smul_apply,radius_smul,radius_rotation he,
    abs_of_pos hδ,Real.mul_rpow hδ.le (radius_nonneg _)]
  ring

/-- Exact moving-frame law for the differentiated, smoothly truncated
potential. Dilation produces no errors from the cutoff annulus. -/
theorem scaled_square (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hd : 0 < d)
    (he : dot e e = 1) (hf : ContDiff ℝ 1 f) :
    scaled δ e 0 (squareVelocity α (δ*d) (transpose e) f) =
      δ^(-α) • squareVelocity α d (ContinuousLinearMap.id ℝ Point) (f ∘ ⇑(δ • rotation e : Mat)) := by
  funext x
  let L := δ • rotation e
  obtain ⟨hi,hu⟩ := squareVelocity_eq ha hb (mul_pos hδ hd) (radius_transpose he) hf (L x)
  have hv := (squareVelocity_eq ha hb hd
    (show ∀ z, radius (ContinuousLinearMap.id ℝ Point z) = radius z from fun _ => rfl)
    (hf.comp L.contDiff) x).2
  change δ⁻¹ • transpose e (squareVelocity α (δ*d) (transpose e) f (L x) - 0)
    = δ^(-α) • squareVelocity α d (ContinuousLinearMap.id ℝ Point) (f ∘ L) x
  rw [sub_zero,hu,hv]
  refine integral_rescale hδ he hi (fun z => ?_)
  unfold L
  rw [rotatedGradient_dilate hf δ e (x-z)]
  simp only [Pi.mul_apply,map_smul,mask_dilate hδ he,green_dilate hδ he,
    ← map_sub, smul_smul]
  congr 1
  field_simp

theorem scaled_square_gradient (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hd : 0 < d)
    (he : dot e e = 1) (hf : SmoothPeriodic f) (x : Point) :
    (transpose e).comp
      ((fderiv ℝ (squareVelocity α (δ*d) (transpose e) f)
        ((δ • rotation e) x)).comp (rotation e)) =
    fderiv ℝ (δ^(-α) • squareVelocity α d (ContinuousLinearMap.id ℝ Point)
      (f ∘ ⇑(δ • rotation e : Mat))) x := by
  rw [← scaled_square ha hb hδ hd he (hf.1.of_le (by simp)),
    scaled_fderiv hδ (PV.Convolution.square_regular ha hb (mul_pos hδ hd)
      (radius_transpose he) hf).1,sub_zero]

/-- The uncut plane field on a lifted profile. The following theorem
provides absolute convergence on the pulled-back periodic data. -/
def planeVelocity (α : ℝ) (g : Field) (x : Point) : Point :=
  PV.coefficient α • ∫ z, compensated α g x z

theorem kernel_dilate (hδ : 0 < δ) (he : dot e e = 1) (α : ℝ) (z : Point) :
    transpose e (kernel α ((δ • rotation e) z)) = (δ⁻¹ * δ^(-α)) • kernel α z := by
  have hj : transpose e (MovingFrame.J (rotation e z)) = MovingFrame.J z := by
    rw [transpose_apply,rotation_apply]
    unfold dot at he
    ext <;> simp only [dot,J_apply] <;>
      linarith only [congrArg (fun r : ℝ => r*z.1) he,congrArg (fun r : ℝ => r*z.2) he]
  change transpose e (radius (δ • rotation e z)^(-2-α) • MovingFrame.J (δ • rotation e z)) =
    (δ⁻¹ * δ^(-α)) • (radius z ^(-2-α) • MovingFrame.J z)
  rw [radius_smul,radius_rotation he,abs_of_pos hδ,Real.mul_rpow hδ.le (radius_nonneg _),
    map_smul,map_smul,map_smul,hj,smul_smul,smul_smul,
    show δ ^ (-2-α) = (δ^2)⁻¹ * δ^(-α) by
      rw [sub_eq_add_neg,Real.rpow_add hδ, Real.rpow_neg hδ.le, Real.rpow_two]]
  congr 1
  field_simp

theorem scaled_velocity (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (he : dot e e = 1)
    (hf : SmoothPeriodic f) :
    ∀ x, Integrable (compensated α (f ∘ ⇑(δ • rotation e : Mat)) x) ∧
    scaled δ e 0 (velocity α f) x = δ^(-α) • planeVelocity α (f ∘ ⇑(δ • rotation e : Mat)) x := by
  intro x
  let L := δ • rotation e
  let G := compensated α f (L x)
  let K := compensated α (f ∘ L) x
  have hi : Integrable G := compensated_integrable ha hb hf (L x)
  have ht (z : Point) : transpose e (G (L z)) = (δ⁻¹ * δ^(-α)) • K z := by
    unfold G K compensated
    rw [map_smul, kernel_dilate hδ he, ← map_sub,Function.comp_apply,Function.comp_apply,
      smul_comm]
  have hj : Integrable (fun z => transpose e (G (L z))) := by
    have hr : Integrable (fun z : Point => G (δ • z)) := hi.comp_smul hδ.ne'
    exact (transpose e).integrable_comp ((rotation_preserving he).integrable_comp_of_integrable hr)
  simp_rw [ht] at hj
  have hn : δ⁻¹ * δ^(-α) ≠ 0 := by positivity
  refine ⟨(integrable_fun_smul_iff hn K).mp hj,?_⟩
  have hv := velocity_eq_integral ha hb hf (velocity_smooth hb.le hf).continuous
    (velocity_periodic α f) (velocity_law hb.le hf) (L x)
  change δ⁻¹ • transpose e (velocity α f (L x) - 0) = δ^(-α) • planeVelocity α (f ∘ L) x
  rw [sub_zero,hv,map_smul,smul_comm, integral_rescale hδ he hi ht,planeVelocity,smul_comm]

end GsqgSingular.OldField
end
