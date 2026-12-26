/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PVCommutator
public import GsqgSingular.Shift
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section

/-!
# Off-plateau representation of the central velocity gradient

For a smooth periodic field constant on a ball about the origin, each
entry of the central velocity gradient is an absolutely convergent
integral on the plane. Its integrand uses the physical kernel with its
Fourier normalization. The constant is subtracted from the field before
using the unperiodized kernel.
-/

noncomputable section

open Set Metric Filter MeasureTheory
open scoped Topology ContDiff
namespace GsqgSingular.Causal.Observed
open PV PV.Convolution

variable {α r B A : ℝ} {f : Field}

def entryKernel (α : ℝ) (i : Bool) (v y : Point) : ℝ :=
  fderiv ℝ (physicalKernel α i) (-y) v

theorem entryKernel_measurable (α : ℝ) (i : Bool) (v : Point) :
    Measurable (entryKernel α i v) := by
  have he : Continuous (fun L : Point →L[ℝ] ℝ => L v) :=
    continuous_id.clm_apply continuous_const
  exact he.measurable.comp ((measurable_fderiv ℝ _).comp measurable_neg)

theorem entryKernel_bound (ha : 1 < α) :
    ∃ B : ℝ, 0 < B ∧ ∀ (i : Bool) (v y : Point), 0 < radius y →
      |entryKernel α i v y| ≤ B * radius y ^ (-2-α) * ‖v‖ := by
  obtain ⟨C, hC, hd⟩ := physicalKernel_fderiv_bound ha
  refine ⟨C, hC, fun i v y hy => ?_⟩
  rw [← Real.norm_eq_abs]
  have hb := hd i (-y) (by rwa [radius_neg])
  rw [radius_neg] at hb
  exact ((fderiv ℝ (physicalKernel α i) (-y)).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hb (norm_nonneg v))

theorem tail_integral (ha : 1 < α) (hr : 0 < r) (hf : Measurable f)
    (hz : ∀ y, radius y ≤ r → f y = 0)
    (hb : ∀ y, r < radius y → |f y| ≤ B * radius y ^ (-2-α)) :
    Integrable f ∧ |∫ y, f y| ≤ B * farMass (α+1) r := by
  have ha' : 1 < α + 1 := by linarith
  let g := fun z => B * radius z ^ (-1-(α+1))
  have hi : Integrable ((exterior r).indicator g) :=
    (integrable_indicator_iff (exterior_measurable r)).mpr ((far_integrable ha' hr).const_mul B)
  have hm (y : Point) : ‖f y‖ ≤ (exterior r).indicator g y := by
    rw [Real.norm_eq_abs]
    by_cases hy : r < radius y
    · rw [indicator_of_mem (show y ∈ exterior r from hy)]
      unfold g
      rw [show -1-(α+1) = -2-α by ring]
      exact hb y hy
    · rw [indicator_of_notMem (show y ∉ exterior r from hy), hz y (not_lt.mp hy), abs_zero]
  refine ⟨hi.mono' hf.aestronglyMeasurable (Eventually.of_forall hm), ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi (Eventually.of_forall hm)).trans_eq ?_
  rw [integral_indicator (exterior_measurable _)]
  unfold g
  rw [integral_const_mul, far_integral ha' hr]

theorem weighted_integrable (ha : 1 < α) (hr : 0 < r) (hf : Measurable f)
    (hz : ∀ y, radius y ≤ r → f y = 0) (hb : ∀ y, |f y| ≤ A) (i : Bool) (v : Point) :
    Integrable (fun y => f y * entryKernel α i v y) := by
  obtain ⟨C, _, h⟩ := entryKernel_bound ha
  refine (tail_integral (B := A * C * ‖v‖) (f := fun y => f y * entryKernel α i v y) ha hr (hf.mul (entryKernel_measurable α i v))
    (fun y hy => by rw [hz y hy, zero_mul]) ?_).1
  intro y hy
  rw [abs_mul]
  exact (mul_le_mul (hb y) (h i v y (hr.trans hy)) (abs_nonneg _)
    ((abs_nonneg _).trans (hb y))).trans_eq (by ring)

private theorem read_component {V : Point → Point} {z : Point} (hd : DifferentiableAt ℝ V z)
    (i : Bool) (v : Point) :
    fderiv ℝ (fun y => component i (V y)) z v = component i (fderiv ℝ V z v) := by
  cases i
  · exact congrArg (fun D : Point →L[ℝ] ℝ => D v) hd.hasFDerivAt.fst.fderiv
  · exact congrArg (fun D : Point →L[ℝ] ℝ => D v) hd.hasFDerivAt.snd.fderiv

theorem gradient_zero (ha : 1 < α) (hu : α < 2) (hr : 0 < r) (hf : SmoothPeriodic f)
    (hz : ∀ y, radius y ≤ r → f y = 0) (hb : ∀ y, |f y| ≤ A) (i : Bool) (v : Point) :
    component i (fderiv ℝ (Synthesis.velocity α f) 0 v) = ∫ y, f y * entryKernel α i v y := by
  let O := ContinuousLinearMap.id ℝ Point
  have hO : ∀ z, radius (O z) = radius z := fun _ => rfl
  let d := r/8
  have hd : 0 < d := by unfold d; positivity
  have he : (fun y => component i (Synthesis.velocity α f y)) =ᶠ[𝓝 (0 : Point)]
      (fun y => component i (exteriorVelocity α d O f y)) := by
    rw [exteriorVelocity_eq ha hu hd hO hf]
    filter_upwards [ball_mem_nhds (0 : Point) (show 0 < r/8 by positivity)] with y hy
    rw [mem_ball, dist_zero_right] at hy
    have hs : ∀ z, radius z ≤ 2*d → f (y-z) = 0 := by
      intro z hZ
      refine hz _ ((radius_le_twice _).trans ?_)
      unfold d at hZ
      linarith only [hr,hy, norm_sub_le y z, norm_le_radius z, hZ]
    have hq : squareVelocity α d O f y = 0 :=
      Prod.ext (square_separated α 1 hd hO false y hs) (square_separated α 1 hd hO true y hs)
    rw [Pi.sub_apply, hq, sub_zero]
  rw [← read_component ((Synthesis.velocity_smooth hu.le hf).differentiable (by simp) 0),
    he.fderiv_eq, exterior_fderiv ha hd hO hf.1.continuous.measurable hb]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  dsimp only
  rw [zero_sub]
  by_cases hy : radius y ≤ r
  · rw [hz y hy, zero_mul, zero_mul]
  · have hnear := correction_eq_physical α hd hO i (z := -y) (by
      rw [radius_neg]
      unfold d
      linarith)
    rw [hnear.fderiv_eq]
    rfl

theorem gradient_flat (ha : 1 < α) (hu : α < 2) (hr : 0 < r) (hf : SmoothPeriodic f)
    (hz : ∀ y, radius y ≤ r → f y = 1) (hb : ∀ y, f y ∈ Icc 0 1) (i : Bool) (v : Point) :
    component i (fderiv ℝ (Synthesis.velocity α f) 0 v) =
      ∫ y, (f y - 1) * entryKernel α i v y := by
  let g := fun y => f y - 1
  have hg : SmoothPeriodic g := ⟨hf.1.sub contDiff_const,
    fun y k => congrArg (· - 1) (hf.2 y k)⟩
  have he : Synthesis.velocity α f = Synthesis.velocity α g :=
    FourierUnique.velocity_unique (Synthesis.velocity_smooth hu.le hf).continuous
      (Synthesis.velocity_smooth hu.le hg).continuous (Synthesis.velocity_periodic _ _)
      (Synthesis.velocity_periodic _ _) (Shift.velocity_sub_const hf.1.continuous
        (Synthesis.velocity_law hu.le hf) 1) (Synthesis.velocity_law hu.le hg)
  rw [he]
  refine gradient_zero (A := 1) ha hu hr hg (fun y hy => sub_eq_zero.mpr (hz y hy)) ?_ _ _
  intro y
  unfold g
  exact abs_le.mpr ⟨by linarith [(hb y).1], by linarith [(hb y).2]⟩

end GsqgSingular.Causal.Observed
