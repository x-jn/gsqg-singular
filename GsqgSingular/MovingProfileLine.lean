/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileJacobian
public import GsqgSingular.OldFieldGraph

@[expose] public section

/-!
# The full central line

All statements hold for bounded measurable profiles on the plane.
No period or estimate for derivatives of the profiles is used.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open PV MovingFrame Stretch EarlyKernel OldField
open PV.Convolution (exteriorVelocity exterior_smooth exterior_symmetry exterior_incompressible
  correction component correction_integrable)

variable {α d k A B e : ℝ} {f g : Field} {x : Point}

theorem Core.add (h : Core f) (k : Core g) : Core (f+g) :=
  fun z hz => congrArg₂ (· + ·) (h z hz) (k z hz)

theorem Core.smul (h : Core f) (r : ℝ) : Core (r • f) :=
  fun z hz => congrArg (r • ·) (h z hz)

theorem jac_add (ha : 1 < α) (hu : α < 2) (hd : 0 < d)
    (hf : Uniform A f) (hg : Uniform B g) (hc : Core f) (hk : Core g)
    (hx : |x.2| ≤ 13/20) :
    jac α d (f+g) x = jac α d f x + jac α d g x := by
  apply ContinuousLinearMap.ext
  intro v
  have h (i : Bool) : component i (jac α d (f+g) x v) =
      component i (jac α d f x v) + component i (jac α d g x v) := by
    rw [jac_kernel ha hu hd (hf.add hg) (hc.add hk) hx,
      jac_kernel ha hu hd hf hc hx,jac_kernel ha hu hd hg hk hx]
    have hi := kernel_integrable (DK_int ha hd i) hf.measurable hf.bound x
    have hj := kernel_integrable (DK_int ha hd i) hg.measurable hg.bound x
    simp only [applyKernel,Pi.add_apply,add_smul,integral_add hi hj]
    rfl
  exact Prod.ext (h false) (h true)

theorem jac_smul (ha : 1 < α) (hu : α < 2) (hd : 0 < d)
    (hf : Uniform A f) (hc : Core f) (hx : |x.2| ≤ 13/20) (r : ℝ) :
    jac α d (r • f) x = r • jac α d f x := by
  apply ContinuousLinearMap.ext
  intro v
  have h (i : Bool) : component i (jac α d (r • f) x v) =
      r • component i (jac α d f x v) := by
    rw [jac_kernel ha hu hd (hf.smul r) (hc.smul r) hx,
      jac_kernel ha hu hd hf hc hx]
    simp only [applyKernel,Pi.smul_apply,smul_assoc,integral_smul]; rfl
  exact Prod.ext (h false) (h true)

theorem jac_integral (ha : 1 < α) (hu : α < 2) (hd : 0 < d)
    (hf : Uniform A f) (hg : Uniform B g) (hc : Core f) (hk : Core g)
    (hx : |x.2| ≤ 13/20) (i : Bool) (v : Point) :
    component i ((jac α d f x - jac α d g x) v) =
      ∫ y, (f y - g y) * fderiv ℝ (K α d i) (x-y) v := by
  have hcomp (x y : Point) : component i (x-y) = component i x - component i y := by
    cases i <;> rfl
  have hi := kernel_integrable (DK_int ha hd i) hf.measurable hf.bound x
  have hj := kernel_integrable (DK_int ha hd i) hg.measurable hg.bound x
  rw [mat_sub_apply,hcomp,jac_kernel ha hu hd hf hc hx,jac_kernel ha hu hd hg hk hx]
  let H := fderiv ℝ (K α d i)
  change applyKernel H f x v - applyKernel H g x v = _
  change (applyKernel H f x - applyKernel H g x) v = _
  have hh : Integrable (fun y => f y • fderiv ℝ (K α d i) (x-y) -
      g y • fderiv ℝ (K α d i) (x-y)) := hi.sub hj
  rw [applyKernel,applyKernel,← integral_sub hi hj,
    ContinuousLinearMap.integral_apply hh]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  exact congrArg (fun L : Point →L[ℝ] ℝ => L v)
    (sub_smul (f y) (g y) (fderiv ℝ (K α d i) (x-y))).symm

theorem shear_line (ha : 1 < α) (hu : α < 2) (hd : 0 < d) (h : Shear A f)
    (hc : Core f) (X : ℝ) :
    jac α d f (X,0) = center α d f := by
  have ht (z : Point) : (fun y => V α d f (y+(X,0))) z = V α d f z := by
    have he (u : Point) := h.axis (z+(X,0)-u) (z-u) (by simp)
    simp only [V,Pi.sub_apply,safe,exteriorVelocity,he]
  have hx : |((X,0) : Point).2| ≤ 13/20 := by norm_num
  have hz : |(0 : Point).2| ≤ 13/20 := by norm_num
  rw [center,jac,jac,(core_near ha hu hd h.toUniform hc hx).fderiv_eq,
    (core_near ha hu hd h.toUniform hc hz).fderiv_eq]
  have hh := congrArg (fun U : Point → Point => fderiv ℝ U 0) (funext ht)
  simpa only [fderiv_translate (V_smooth ha hd h.toUniform),zero_add] using hh

theorem shear_center (ha : 1 < α) (hu : α < 2) (hd : 0 < d) (h : Shear A f)
    (hc : Core f) :
    center α d f = EarlyStretch.base (entries (center α d f)).b := by
  let D := center α d f
  let r := fun t : ℝ => (t,(0:ℝ))
  have hr : HasDerivAt r ((1,0) : Point) 0 :=
    (hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const _ (0:ℝ))
  have hw := ((V_smooth ha hd h.toUniform).differentiable (by simp) (r 0)).hasFDerivAt.comp_hasDerivAt
    0 hr
  have heq : V α d f ∘ r = (fun _ => V α d f 0) := by
    funext t
    have he (u : Point) := h.axis (r t-u) (0-u) (by simp [r])
    simp only [Function.comp_apply,V,Pi.sub_apply,safe,exteriorVelocity,he]
  rw [heq] at hw
  have h₀ : D (1,0) = 0 := by
    rw [show D = fderiv ℝ (V α d f) 0 from
      (core_near ha hu hd h.toUniform hc (x := 0) (by norm_num)).fderiv_eq]
    exact hw.unique (hasDerivAt_const _ _)
  have h₁ : (D (0,1)).2 = 0 := by
    have ht := center_trace ha hu hd h.toUniform hc
    change (D (1,0)).1 + (D (0,1)).2 = 0 at ht
    simpa [h₀] using ht
  apply ContinuousLinearMap.ext
  intro v
  change D v = EarlyStretch.base (entries D).b v
  have hD : D v = v.2 • D (0,1) := by
    calc
      D v = D (v.1 • ((1,0) : Point) + v.2 • ((0,1) : Point)) := by
        congr 1
        ext <;> simp
      _ = _ := by rw [map_add,map_smul,map_smul,h₀,smul_zero,zero_add]
  rw [hD,EarlyStretch.base_apply]
  ext <;> simp [entries,h₁,mul_comm]

theorem ext_harmonic (ha : 1 < α) (hu : α < 2) (hd : 0 < d)
    (h : Harmonic A k f) (X : ℝ) :
    fderiv ℝ (exteriorVelocity α d identityMap f) (X,0) =
      Real.cos (k*X) • fderiv ℝ (exteriorVelocity α d identityMap f) 0 := by
  let U := exteriorVelocity α d identityMap f
  let v : Point := (X,0)
  let s := Real.cos (k*X)
  have hs : Solenoidal U :=
    Solenoidal.of_div (exterior_smooth ha hd identity_radius h.measurable h.bound)
      (exterior_symmetry _ _ _ h.even)
      (exterior_incompressible ha hd identity_radius h.measurable h.bound)
  have hh : (fun z => U (z+v)) + (fun z => U (z+ -v)) = (2*s) • U := by
    funext z
    have he (i : Bool) :
        component i (U (z+v)) + component i (U (z+ -v)) = (2*s) * component i (U z) := by
      let H := correction α 1 d identityMap i
      have hi (a : Point) : Integrable fun w => H w * f (a-w) :=
        (correction_integrable ha hu zero_lt_one hd identity_radius i).1.mul_bdd (c := A)
          (h.measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
          (Eventually.of_forall fun _ => h.bound _)
      have hh' (a : Point) : component i (U a) = ∫ w, H w * f (a-w) := by
        cases i <;> rfl
      rw [hh',hh',hh',←integral_add (hi _) (hi _),←integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      change H w * f (z + v - w) + H w * f (z + -v - w) = 2*s*(H w * f (z-w))
      rw [←mul_add,show z+v-w = z-w+v by abel,show z+ -v-w = z-w+ -v by abel,
        show -v = ((-X,0) : Point) by ext <;> simp [v]]
      exact (congrArg (H w * ·) (h.symmetric_shift (z-w) X)).trans (mul_left_comm _ _ _)
    exact Prod.ext (he false) (he true)
  have hg := congrArg (fun V : Point → Point => fderiv ℝ V 0) hh
  have hdiff (a : Point) : DifferentiableAt ℝ (fun z => U (z+a)) 0 :=
    (hs.smooth.differentiable (by simp) _).comp 0 (differentiableAt_id.add_const a)
  change fderiv ℝ ((fun z => U (z+v)) + (fun z => U (z+ -v))) 0 =
    fderiv ℝ ((2*s) • U) 0 at hg
  rw [fderiv_add (hdiff v) (hdiff (-v)),fderiv_translate hs.smooth,
    fderiv_translate hs.smooth,zero_add,zero_add,hs.deriv_even,
    fderiv_const_smul_field,Pi.smul_apply,← two_smul ℝ,mul_smul] at hg
  exact (smul_right_injective _ (two_ne_zero : (2:ℝ) ≠ 0)) hg

theorem harmonic_line (ha : 1 < α) (hu : α < 2) (hd : 0 < d)
    (h : Harmonic A k f) (hc : Core f) (X : ℝ) :
    jac α d f (X,0) = Real.cos (k*X) • center α d f := by
  rw [center,jac_eq ha hu hd h.toUniform hc (by norm_num),
    jac_eq ha hu hd h.toUniform hc (by norm_num),h.center ha,ext_harmonic ha hu hd h,
    smul_sub]

end GsqgSingular.MovingProfile
end
