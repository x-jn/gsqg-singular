/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/FlowIntegral.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0. -/
module

public import GsqgSingular.Spec
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc

@[expose] public section

/-!
# Integration on the unit time interval

The Volterra operator for the trajectory equation in ou:local. This is
a bounded linear map between Banach spaces with the uniform norm, so that
the primitive can be differentiated with respect to data in the path space.
-/
noncomputable section
open MeasureTheory Set

namespace GsqgSingular.FlowIntegral

public abbrev I := Icc (0 : ℝ) 1

public def extPath (f : C(I, Point)) (r : ℝ) : Point :=
  f (projIcc 0 1 zero_le_one r)

public theorem extPath_continuous (f : C(I, Point)) : Continuous (extPath f) :=
  f.continuous.comp continuous_projIcc

public def volterra : C(I, Point) →ₗ[ℝ] C(I, Point) where
  toFun f :=
    ⟨fun t => ∫ r in (0:ℝ)..t.val, extPath f r,
      (intervalIntegral.continuous_primitive
        (fun a b => (extPath_continuous f).intervalIntegrable a b) 0).comp
        continuous_subtypeVal⟩
  map_add' f g := by
    apply ContinuousMap.ext
    intro t
    exact intervalIntegral.integral_add
      ((extPath_continuous f).intervalIntegrable 0 t.val)
      ((extPath_continuous g).intervalIntegrable 0 t.val)
  map_smul' a f := by
    apply ContinuousMap.ext
    intro t
    exact intervalIntegral.integral_smul a (extPath f)

public theorem bound (f : C(I, Point)) : ‖volterra f‖ ≤ 1 * ‖f‖ := by
  rw [one_mul]
  apply ((volterra f).norm_le (norm_nonneg _)).mpr
  intro t
  change ‖∫ r in (0:ℝ)..t.val, extPath f r‖ ≤ ‖f‖
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ‖f‖) (fun r _ => f.norm_coe_le_norm _)).trans ?_
  rw [sub_zero, abs_of_nonneg t.property.1]
  exact mul_le_of_le_one_right (norm_nonneg _) t.property.2

/-- Primitive with lower limit zero on the rescaled segment. -/
def J : C(Icc (0:ℝ) 1, Point) →L[ℝ] C(Icc (0:ℝ) 1, Point) :=
  volterra.mkContinuous 1 bound

theorem norm_J : ‖J‖ ≤ 1 := volterra.mkContinuous_norm_le zero_le_one bound

theorem J_apply (f : C(Icc (0:ℝ) 1, Point)) (t : Icc (0:ℝ) 1) :
    J f t = ∫ r in (0:ℝ)..t.val, f (projIcc 0 1 zero_le_one r) := rfl

/-- Fundamental theorem of calculus, with just the within-interval
derivatives at both faces. -/
theorem J_trajectory (f : C(Icc (0:ℝ) 1, Point)) (g : ℝ → Point)
    (hg : ∀ (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1),
      HasDerivWithinAt g (f ⟨r,hr⟩) (Icc (0:ℝ) 1) r) (t : Icc (0:ℝ) 1) :
    J f t = g t - g 0 := by
  have hc : ContinuousOn g (Icc (0:ℝ) 1) := fun r hr => (hg r hr).continuousWithinAt
  change (∫ r in (0:ℝ)..t.val, extPath f r) = _
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.property.1
    (hc.mono (Icc_subset_Icc_right t.property.2)) ?_
    ((extPath_continuous f).intervalIntegrable _ _)
  intro r hr
  have h : r ∈ Ioo (0:ℝ) 1 := ⟨hr.1, hr.2.trans_le t.property.2⟩
  rw [extPath, projIcc_of_mem _ (Ioo_subset_Icc_self h)]
  exact (hg r (Ioo_subset_Icc_self h)).hasDerivAt (Icc_mem_nhds h.1 h.2)

end GsqgSingular.FlowIntegral
