/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileJacobian

@[expose] public section

/-!
# The central Jacobian as a matrix-valued convolution

The compact support and the first moment bound hold for the single
matrix kernel, uniformly in the square cutoff. This also gives the
integral formula for every entry with the same exceptional set.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open PV MovingFrame OldField
open PV.Convolution (component)

variable {α d A B : ℝ} {f g : Field} {x : Point}

def rows : ((Point →L[ℝ] ℝ) × (Point →L[ℝ] ℝ)) ≃ₗᵢ[ℝ] Mat :=
  ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) ℝ

def matKernel (α d : ℝ) (z : Point) : Mat :=
  rows (fderiv ℝ (K α d false) z,fderiv ℝ (K α d true) z)

theorem matKernel_eval (α d : ℝ) (i : Bool) (z v : Point) :
    component i (matKernel α d z v) = fderiv ℝ (K α d i) z v := by
  cases i <;> rfl

theorem matKernel_smooth (α : ℝ) (hd : 0 < d) : ContDiff ℝ ∞ (matKernel α d) :=
  rows.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
    (((K_smooth α hd false).fderiv_right (by simp)).prodMk
      ((K_smooth α hd true).fderiv_right (by simp)))

theorem matKernel_zero (α : ℝ) (hd : small ≤ d) {z : Point} (hz : d < ‖z‖) :
    matKernel α d z = 0 := by
  rw [matKernel,DK_zero α hd _ hz,DK_zero α hd _ hz]
  exact map_zero rows

theorem matKernel_integrable (ha : 1 < α) (hd : 0 < d) :
    Integrable (matKernel α d) :=
  rows.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp
    ((DK_int ha hd false).prodMk (DK_int ha hd true))

theorem matKernel_moment (ha : 1 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ d, small ≤ d → ∀ z,
      (1+radius z)*‖matKernel α d z‖ ≤ C * tail α z := by
  obtain ⟨C,hC,h⟩ := K_moment ha
  refine ⟨C,hC,?_⟩
  intro d hd z
  rw [matKernel,rows.norm_map,Prod.norm_def]
  rcases le_total ‖fderiv ℝ (K α d false) z‖ ‖fderiv ℝ (K α d true) z‖ with hh|hh
  · rw [max_eq_right hh]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (h d hd true z)
  rw [max_eq_left hh]
  exact (le_add_of_nonneg_left (norm_nonneg _)).trans (h d hd false z)

def entry (i : Bool) (v : Point) : Mat →L[ℝ] ℝ :=
  (if i then ContinuousLinearMap.snd ℝ ℝ ℝ else ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.apply ℝ Point v)

theorem entry_eval (i : Bool) (v : Point) (A : Mat) :
    entry i v A = component i (A v) := by
  cases i <;> rfl

theorem jac_matrix (ha : 1 < α) (hu : α < 2) (hd : 0 < d) (hf : Uniform A f)
    (hc : Core f) (hx : |x.2| ≤ 13/20) :
    jac α d f x = ∫ y, f y • matKernel α d (x-y) := by
  have hi := kernel_integrable (matKernel_integrable ha hd) hf.measurable hf.bound x
  apply ContinuousLinearMap.ext
  intro v
  have h (i : Bool) :
      component i (jac α d f x v) = entry i v (∫ y, f y • matKernel α d (x-y)) := by
    rw [jac_kernel ha hu hd hf hc hx,applyKernel,ContinuousLinearMap.integral_apply
      (kernel_integrable (DK_int ha hd i) hf.measurable hf.bound x),
      ← (entry i v).integral_comp_comm hi]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change (f y • fderiv ℝ (K α d i) (x-y)) v = entry i v (f y • matKernel α d (x-y))
    rw [map_smul,entry_eval,matKernel_eval]
    rfl
  exact Prod.ext (h false) (h true)

/-- Exact integral formula including the reference shear. -/
theorem center_formula (ha : 1 < α) (hu : α < 2) (hd : 0 < d) (hf : Uniform A f)
    (hg : Uniform B g) (hc : Core f) (hk : Core g) :
    Integrable (fun y => (f y-g y) • matKernel α d (-y)) ∧
    center α d f = center α d g + ∫ y, (f y-g y) • matKernel α d (-y) := by
  have hi := kernel_integrable (matKernel_integrable ha hd) hf.measurable hf.bound 0
  have hj := kernel_integrable (matKernel_integrable ha hd) hg.measurable hg.bound 0
  have hx : |(0 : Point).2| ≤ 13/20 := by norm_num
  simp only [zero_sub] at hi hj
  have he : (fun y => (f y-g y) • matKernel α d (-y)) =
      (fun y => f y • matKernel α d (-y) - g y • matKernel α d (-y)) :=
    funext fun y => sub_smul (f y) (g y) (matKernel α d (-y))
  rw [he]
  constructor
  · exact hi.sub hj
  rw [center,center,jac_matrix ha hu hd hf hc hx,jac_matrix ha hu hd hg hk hx]
  simp only [zero_sub]
  rw [integral_sub hi hj]
  abel

end GsqgSingular.MovingProfile
end
