/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.StripLimitAngular
public import GsqgSingular.StripLimitPoint

@[expose] public section

/-!
# A disk constraint on the moving-frame coefficients at a scalar maximum

For a Euclidean unit vector e write χ and ω for the components of
Dₑu along e and Je. The pair (χ,ω) lies in a disk centred at (0,−Z/2)
of radius (2+α)Z/(2α). This controls stretching and angular motion
simultaneously, with a uniform coefficient for 1 < α < 2.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
namespace GsqgSingular.StripLimit
open Terminal Synthesis MovingFrame

variable {α : ℝ} {f : Field} {u : Point → Point} {e : Point}

namespace MaxKernel

theorem angular_circle (he : dot e e = 1) (α : ℝ) (y : Point) :
    angular α y e e ^ 2 + (angular α y e (J e) + α/2) ^ 2 = ((2+α)/2)^2 := by
  have hj : dot (J e) e = 0 := by simp only [dot,J_apply]; ring
  have hr (x : Point) : dot (J x) (J e) = dot x e := by simp only [dot,J_apply]; ring
  have hy : dot y e ^ 2 + dot (J y) e ^ 2 = PV.sqLen y := by
    have h : dot y e ^ 2 + dot (J y) e ^ 2 = PV.sqLen y * dot e e := by
      simp only [PV.sqLen,dot,J_apply]
      ring
    rw [h,he,mul_one]
  rw [angular,angular,hj,hr,hr,he]
  by_cases h : PV.sqLen y = 0
  · rw [h,div_zero]
    ring
  apply sub_eq_zero.mp
  calc
    _ = ((α+2)^2 * dot y e ^ 2 / PV.sqLen y ^ 2) *
        (dot y e ^ 2 + dot (J y) e ^ 2 - PV.sqLen y) := by field_simp; ring
    _ = 0 := by rw [hy,sub_self,mul_zero]

private theorem angular_support (he : dot e e = 1) (ha : 1 < α) (y : Point) (X Y : ℝ) :
    X * angular α y e e + Y * (angular α y e (J e) + α/2) ≤
      Real.sqrt (X^2+Y^2) * ((2+α)/2) := by
  have hn : 0 ≤ (2+α)/2 := by linarith
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hn)
  rw [mul_pow,Real.sq_sqrt (by positivity),← angular_circle he α y]
  linarith only [sq_nonneg (X * (angular α y e (J e) + α/2) - Y * angular α y e e)]

/-- Support inequality in an arbitrary direction (X,Y). -/
theorem strain_support (ha : 1 < α) (hu : α < 2) (hf : SmoothPeriodic f)
    (hm : ∀ x, f x ≤ f 0) (hc : Continuous u) (hp : Periodic u) (hl : VelocityLaw α f u)
    (he : dot e e = 1) (X Y : ℝ) :
    X * chi (fderiv ℝ u 0) e + Y * (omega (fderiv ℝ u 0) e + Z α f / 2) ≤
      Real.sqrt (X^2+Y^2) * ((2+α)/2) * (Z α f / α) := by
  let C := Real.sqrt (X^2+Y^2) * ((2+α)/2)
  obtain ⟨hi,hx⟩ := paired_integral ha hu hf hm hc hp hl e e
  obtain ⟨hj,hy⟩ := paired_integral ha hu hf hm hc hp hl e (J e)
  obtain ⟨hw,hw'⟩ := weight_integral ha hu hf hm
  have hbound : ∀ y, X * paired α f e e y +
      Y * (paired α f e (J e) y + α/2 * weight α f y) ≤ C * weight α f y := by
    intro y
    have hpos : 0 ≤ weight α f y := mul_nonneg
      (inv_nonneg.mpr (mul_pos (zero_lt_one.trans ha) (PV.normal_pos ha hu)).le)
      (deficit_nonneg α hm y)
    rw [paired_eq,paired_eq]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (angular_support he ha y X Y) hpos)
    exact le_of_eq (by ring)
  have hi' := hi.const_mul X
  have hw'' := hw.const_mul (α/2)
  have hj' := (hj.add hw'').const_mul Y
  have hl' := integral_mono (hi'.add hj') (hw.const_mul C) hbound
  rw [integral_add' hi' hj',integral_const_mul,integral_const_mul,
    integral_add' hj hw'',integral_const_mul,integral_const_mul,← hx,← hy,hw'] at hl'
  have hdot (x y : Point) : dot x y = dot y x := by unfold dot; ring
  rw [chi,omega,hdot e,hdot (J e)]
  have ha' := zero_lt_one.trans ha
  rw [show α/2 * (Z α f / α) = Z α f / 2 by field_simp] at hl'
  exact hl'

theorem strain_disk_zero (ha : 1 < α) (hu : α < 2) (hf : SmoothPeriodic f)
    (hm : ∀ x, f x ≤ f 0) (hc : Continuous u) (hp : Periodic u) (hl : VelocityLaw α f u)
    (he : dot e e = 1) :
    chi (fderiv ℝ u 0) e ^ 2 + (omega (fderiv ℝ u 0) e + Z α f / 2)^2 ≤
      ((2+α)/(2*α) * Z α f)^2 := by
  let X := chi (fderiv ℝ u 0) e
  let Y := omega (fderiv ℝ u 0) e + Z α f / 2
  let R := Real.sqrt (X^2+Y^2)
  have hs : R^2 = X^2 + Y^2 := Real.sq_sqrt (by positivity)
  have h := strain_support ha hu hf hm hc hp hl he X Y
  change X * X + Y * Y ≤ R * ((2+α)/2) * (Z α f / α) at h
  change X^2 + Y^2 ≤ _
  rw [← hs]
  rw [← sq,← sq,← hs,show R * ((2+α)/2) * (Z α f / α) =
    R * ((2+α)/(2*α) * Z α f) by ring] at h
  rcases (Real.sqrt_nonneg (X^2+Y^2)).eq_or_lt with h₀ | hr
  · exact (show R^2 = 0 by rw [show R = 0 from h₀.symm]; ring).trans_le (sq_nonneg _)
  rw [sq] at h
  exact pow_le_pow_left₀ hr.le (le_of_mul_le_mul_left h hr) 2

end MaxKernel

theorem strain_disk (ha : 1 < α) (hu : α < 2) (hf : SmoothPeriodic f)
    (hc : Continuous u) (hp : Periodic u) (hl : VelocityLaw α f u)
    {x : Point} (hm : ∀ y, f y ≤ f x) (he : dot e e = 1) :
    chi (fderiv ℝ u x) e ^ 2 + (omega (fderiv ℝ u x) e + fractional α f x / 2)^2 ≤
      ((2+α)/(2*α) * fractional α f x)^2 := by
  have hg := translated_smooth hf x
  have h := MaxKernel.strain_disk_zero ha hu hg (fun y => by rw [add_zero]; exact hm _)
    (velocity_smooth hu.le hg).continuous (velocity_periodic _ _) (velocity_law hu.le hg) he
  rw [translated_Z ha hu hf,← translated_velocity ha hu hf hc hp hl,
    fderiv_comp_add_left,add_zero] at h
  exact h

end GsqgSingular.StripLimit
