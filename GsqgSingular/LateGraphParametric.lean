/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphMotion
public import GsqgSingular.LateGraphShear
public import GsqgSingular.LateIterationSpace
public import GsqgSingular.PropagatorMoving

@[expose] public section

/-!
# Uniform convergence of the moving clock on a common interval
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
open Set Filter
open scoped ENNReal Topology
namespace GsqgSingular.LateGraph.Motion
open Horizontal VerticalJet Capped Propagator Hyperplane LateIteration

variable {L E α ε Q K a : ℝ} {m : ℕ} {φ χ : ℝ → ℝ}
  {Z : Type*} [TopologicalSpace Z] {D : Z → Motion L E} {G : Grid}

structure Parametric (D : Z → Motion L E) (a : ℝ) : Prop where
  start : ∀ x, a ≤ (D x).s
  scale : ∀ x, TendstoUniformlyOn (fun y => extendLeft (D y).s (D y).lam)
    (extendLeft (D x).s (D x).lam) (𝓝 x) (Icc a 0)
  shear : ∀ x, TendstoUniformlyOn (fun y => extendLeft (D y).s (D y).B)
    (extendLeft (D x).s (D x).B) (𝓝 x) (Icc a 0)

theorem track_clock {P : Z → Moving} (f : Z → ℝ → ℝ) (v : ∀ z, C((P z).Time,ℝ))
    (he : ∀ z t, v z t = f z t)
    (h : ∀ x, TendstoUniformlyOn (fun y => extendLeft (P y).a (f y))
      (extendLeft (P x).a (f x)) (𝓝 x) (Icc a 0)) :
    Continuous fun z => (v z).comp (clamp (Icc a 0) (P z)) := by
  have eq (z : Z) :
      ((v z).comp (clamp (Icc a 0) (P z)) : Icc a (0:ℝ) → ℝ) =
      (fun t : Icc a (0:ℝ) => extendLeft (P z).a (f z) t.val) := by
    funext t
    rw [ContinuousMap.comp_apply,he]
    change f z (projIcc (P z).a 0 (P z).interval t) = f z (max (P z).a t.val)
    rw [coe_projIcc,min_eq_right t.property.2]
  refine continuous_iff_continuousAt.mpr fun z => ?_
  apply ContinuousMap.tendsto_iff_tendstoUniformly.mpr
  simp only [eq]
  exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp (h z)

namespace Parametric
variable (h : Parametric D a)

include h

theorem freq_continuous : Continuous fun z => (D z).f := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have hz := (h.scale z).tendsto_at
    (right_mem_Icc.mpr ((h.start z).trans (D z).negative.le))
  have he (y : Z) : extendLeft (D y).s (D y).lam 0 = (D y).f := by
    rw [extendLeft,max_eq_right (D y).negative.le,(D y).law.final]
  change Tendsto (fun y => (D y).f) (𝓝 z) (𝓝 (D z).f)
  simpa only [he] using hz

theorem scale_continuous (α : ℝ) (b c : ℕ) :
    Continuous fun z => ((D z).stretch α b c).lam.comp
      (clamp (Icc a 0) ((D z).clock α b c)) :=
  track_clock (P := fun z => (D z).clock α b c) (fun z => (D z).lam)
    (fun z => (D z).scalePath) (fun _ _ => rfl) h.scale

theorem shear_continuous (w : StripProfile α ε φ) (m b c : ℕ) :
    Continuous fun z => (Moving.shear w m (P := (D z).clock α b c)
      (D z).shearPath).comp (clamp (Icc a 0) ((D z).clock α b c)) := by
  have hc := track_clock (P := fun z => (D z).clock α b c) (a := a)
    (fun z => (D z).B) (fun z => (D z).shearPath) (fun _ _ => rfl) h.shear
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (Complex.continuous_ofReal.comp
    ((hc.comp continuous_fst).eval continuous_snd)).smul continuous_const

end Parametric
end GsqgSingular.LateGraph.Motion
