/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileKernel
public import GsqgSingular.MovingProfileMoment

@[expose] public section

/-!
# Local estimates for the compact-square convolution

The Jacobian is tested against pointwise errors that may grow linearly
in the distance to the observation point, without any factor of d.
Only values in the d-square contribute.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open PV MovingFrame OldField EarlyKernel
open PV.Convolution (component correction exteriorVelocity exterior_smooth exterior_fderiv)

variable {α d A B C E : ℝ} {f g : Field} {x : Point}

theorem K_moment (ha : 1 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ d, small ≤ d → ∀ i z,
      ‖K α d i z‖ + (1+radius z)*‖fderiv ℝ (K α d i) z‖ ≤ C * tail α z := by
  obtain ⟨C,hC,h⟩ := corr_moment ha
  refine ⟨C+C,by positivity,fun d hd i z => ?_⟩
  rw [DK_eq α (small_pos.trans_le hd),K,localK,Pi.sub_apply,add_mul C C]
  have hn := radius_nonneg z
  refine (add_le_add (norm_sub_le _ _) (mul_le_mul_of_nonneg_left (norm_sub_le _ _)
    (show 0 ≤ 1+radius z by positivity))).trans ?_
  rw [mul_add,add_add_add_comm]
  exact add_le_add (h small le_rfl i z) (h d hd i z)

theorem velocity_kernel (ha : 1 < α) (hu : α < 2) (hd : 0 < d) (hf : Uniform A f)
    (hc : Core f) (hx : |x.2| ≤ 13/20) (i : Bool) :
    component i (Kd α d f x) = applyKernel (K α d i) f x := by
  rw [core_eq ha hu hd hf hc (show |x.2| ≤ 7/10 by linarith),V_component ha hu hd hf,
    applyKernel,←(reflect_preserving x).integral_comp' (fun y => f y • K α d i (x-y))]
  have ht (z : Point) : reflect x z = x-z := rfl
  simp [ht,mul_comm]

theorem jac_kernel (ha : 1 < α) (hu : α < 2) (hd : 0 < d) (hf : Uniform A f)
    (hc : Core f) (hx : |x.2| ≤ 13/20) (i : Bool) (v : Point) :
    component i (jac α d f x v) = applyKernel (fderiv ℝ (K α d i)) f x v := by
  have hread {U : Point → Point} (h : DifferentiableAt ℝ U x) :
      component i (fderiv ℝ U x v) = fderiv ℝ (fun z => component i (U z)) x v := by
    cases i
    · exact congrArg (fun D : Point →L[ℝ] ℝ => D v) h.hasFDerivAt.fst.fderiv.symm
    · exact congrArg (fun D : Point →L[ℝ] ℝ => D v) h.hasFDerivAt.snd.fderiv.symm
  have hcomp (x y : Point) : component i (x-y) = component i x - component i y := by
    cases i <;> rfl
  have he (r : ℝ) (hr : 0 < r) :
      fderiv ℝ (fun y => component i (exteriorVelocity α r identityMap f y)) x v =
        applyKernel (fderiv ℝ (correction α 1 r identityMap i)) f x v := by
    have hi := kernel_integrable (corr_int ha hr i) hf.measurable hf.bound x
    rw [exterior_fderiv ha hr identity_radius hf.measurable hf.bound,applyKernel,
      ContinuousLinearMap.integral_apply hi]
    rfl
  rw [jac_eq ha hu hd hf hc hx,mat_sub_apply,hcomp,hread ((hf.smooth ha).differentiable
    (by simp) x),hread ((exterior_smooth ha hd identity_radius hf.measurable
    hf.bound).differentiable (by simp) x),safe,he _ small_pos,he _ hd]
  have hi (r : ℝ) (hr : 0 < r) :=
    kernel_integrable (corr_int ha hr i) hf.measurable hf.bound x
  simp only [applyKernel,DK_eq α hd,localK,smul_sub,integral_sub (hi _ small_pos) (hi _ hd)]
  rfl

theorem compare_kernel {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {H : Point → F} (ha : 1 < α) (hf : Uniform A f) (hg : Uniform B g)
    (hH : Integrable H)
    (he : ∀ y : Point, |f y - g y| * ‖H (x-y)‖ ≤ E * (C * tail α (x-y))) :
    ‖applyKernel H f x - applyKernel H g x‖ ≤ C * farMass α (small/4) * E := by
  have hi : Integrable fun y => E * (C * tail α (x-y)) :=
    (((reflect_preserving x).integrable_comp_of_integrable (tail_integrable ha)).const_mul C).const_mul E
  rw [applyKernel,applyKernel,← integral_sub (kernel_integrable hH hf.measurable hf.bound x)
    (kernel_integrable hH hg.measurable hg.bound x)]
  refine (norm_integral_le_of_norm_le hi (Eventually.of_forall fun y => ?_)).trans_eq ?_
  · rw [← sub_smul,norm_smul,Real.norm_eq_abs]
    exact he y
  · rw [integral_const_mul,integral_const_mul,tail_integral ha]
    ring

/-- Local control of the undifferentiated velocity and of the Jacobian,
with a linear weight on the input of the latter estimate. -/
theorem local_estimates (ha : 1 < α) (hu : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d A B E : ℝ} {f g : Field} {x : Point},
      small ≤ d → Uniform A f → Uniform B g → Core f → Core g → |x.2| ≤ 13/20 → 0 ≤ E →
      ((∀ y, ‖x-y‖ ≤ d → |f y - g y| ≤ E) → ‖Kd α d f x - Kd α d g x‖ ≤ C*E) ∧
      ((∀ y, ‖x-y‖ ≤ d → |f y - g y| ≤ E*(1+radius (x-y))) →
        ‖jac α d f x - jac α d g x‖ ≤ C*E) := by
  obtain ⟨C,hC,h⟩ := K_moment ha
  have ht := farMass_pos ha (show 0 < small/4 by norm_num [small])
  refine ⟨C * farMass α (small/4),by positivity,?_⟩
  intro d A B E f g x hd hf hg hc hk hx hE
  have hd' := small_pos.trans_le hd
  constructor
  · intro he
    have hh (i : Bool) : ‖component i (Kd α d f x) - component i (Kd α d g x)‖ ≤
        C * farMass α (small/4) * E := by
      rw [velocity_kernel ha hu hd' hf hc hx,velocity_kernel ha hu hd' hg hk hx]
      refine compare_kernel ha hf hg (K_int ha hu hd' i).1 (fun y => ?_)
      have hn := radius_nonneg (x-y)
      by_cases hy : ‖x-y‖ ≤ d
      · exact mul_le_mul (he y hy) ((le_add_of_nonneg_right
          (mul_nonneg (by positivity) (norm_nonneg _))).trans (h d hd i (x-y))) (norm_nonneg _) hE
      · rw [K_zero α hd i (lt_of_not_ge hy),norm_zero,mul_zero]
        exact mul_nonneg hE (mul_nonneg hC.le (tail_nonneg _ _))
    rw [Prod.norm_def]
    exact max_le (hh false) (hh true)
  · intro he
    have hh (i : Bool) :
        ‖applyKernel (fderiv ℝ (K α d i)) f x - applyKernel (fderiv ℝ (K α d i)) g x‖ ≤
        C * farMass α (small/4) * E := by
      refine compare_kernel ha hf hg (DK_int ha hd' i) (fun y => ?_)
      by_cases hy : ‖x-y‖ ≤ d
      · refine (mul_le_mul_of_nonneg_right (he y hy) (norm_nonneg _)).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (norm_nonneg _)).trans
          (h d hd i (x-y))) hE
      · rw [DK_zero α hd i (lt_of_not_ge hy),norm_zero,mul_zero]
        exact mul_nonneg hE (mul_nonneg hC.le (tail_nonneg _ _))
    refine ContinuousLinearMap.opNorm_le_bound _ (show 0 ≤ C * farMass α (small/4) * E
      by positivity) (fun v => ?_)
    have hv (i : Bool) : ‖component i (jac α d f x v) - component i (jac α d g x v)‖ ≤
        C * farMass α (small/4) * E * ‖v‖ := by
      rw [jac_kernel ha hu hd' hf hc hx,jac_kernel ha hu hd' hg hk hx]
      exact ContinuousLinearMap.le_of_opNorm_le _ (hh i) v
    rw [Prod.norm_def]
    exact max_le (hv false) (hv true)

end GsqgSingular.MovingProfile
end
