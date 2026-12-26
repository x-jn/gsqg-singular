/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowSegment
public import GsqgSingular.FlowFrame

@[expose] public section

/-!
# The actual derivative of the periodic gSQG flow along a characteristic

The comparison input is kept separate from the gradient identity. In
particular the argument also applies to subintervals of the trajectory.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real MeasureTheory Filter MovingFrame TorusFlow

variable {α S a b K : ℝ} {f : Field} {θ : Path} {U V : Velocity} {X Y : ℝ → Point}
  {g : ℝ → ℝ} {P : ℝ → Set Point}

def along (U : Velocity) (X : ℝ → Point) (r : ℝ) : Mat := fderiv ℝ (U r) (X r)

theorem along_cont (h : Regular S U) (hx : Trajectory S U X) :
    ContinuousOn (along U X) (Icc 0 S) := by
  have hc : ContinuousOn X (Icc 0 S) := fun t ht => (hx t ht).continuousWithinAt
  exact h.derivative.comp (continuousOn_id.prodMk hc) fun _ ht => ⟨ht,trivial⟩

theorem trajectory_ac (h : Regular S U) (hx : Trajectory S U X) :
    AbsolutelyContinuousOnInterval X 0 S := by
  have hc : ContinuousOn X (Icc 0 S) := fun t ht => (hx t ht).continuousWithinAt
  exact ac_of_deriv h.positive.le hx
    (h.continuous.comp (continuousOn_id.prodMk hc) fun _ ht => ⟨ht,trivial⟩)

theorem trajectory_ae (hx : Trajectory S U X) (ht : Icc a b ⊆ Icc 0 S) :
    ∀ᵐ r, r ∈ Icc a b → HasDerivAt X (U r (X r)) r := by
  filter_upwards [ae_interior 0 S] with r h hr
  exact (hx _ (ht hr)).hasDerivAt (Icc_mem_nhds (h (ht hr)).1 (h (ht hr)).2)

theorem jacobian_along (h : Solves α f S θ U) (hx : Trajectory S U X)
    (u v : Icc 0 S) :
    fderiv ℝ (flow (of_solves h) u v) (X u) =
      Propagator.flow (along_cont (of_solves h) hx) u v := by
  let hc := along_cont (of_solves h) hx
  apply ContinuousLinearMap.ext
  intro x
  have hy : FlowJacobian.Variation S U X (fun r => Propagator.flow hc u r x) :=
    Propagator.flow_deriv hc u.property x
  have he := FlowJacobian.flow_variation h hx hy u v
  rw [Propagator.flow_self hc u.property] at he
  exact he

theorem CommonGrowth.jacobian (hG : CommonGrowth (samples U V P) g a b K)
    (h : Solves α f S θ U) (hx : Trajectory S U X)
    (u v : Icc 0 S) (hu : u.val ∈ Icc a b) (hv : v.val ∈ Icc u.val b)
    (hP : ∀ t ∈ Icc a b, X t ∈ P t)
    (hS : Icc a b ⊆ Icc 0 S) (hg : 0 < g u) (hg' : 0 ≤ g v) (hk : 0 ≤ K) :
    opE (fderiv ℝ (flow (of_solves h) u v) (X u)) =
      opE (fderiv ℝ (flow (of_solves h) v u) (X v)) ∧
    opE (fderiv ℝ (flow (of_solves h) u v) (X u)) ≤ K * (g v / g u) := by
  rw [jacobian_along h hx,jacobian_along h hx]
  have hgA := hG (along U X) (Filter.Eventually.of_forall fun _ ht =>
    mem_hull (Or.inl (mem_image_of_mem _ (hP _ ht))))
  let hc := along_cont (of_solves h) hx
  refine hgA.propagator (.of_forall fun _ ht => FlowJacobian.trace_zero h (hS ht) _)
    hu hv hg hg' hk (Φ := Propagator.flow hc u) ?_
    (Propagator.flow_self hc u.property) (Propagator.flow_cancel hc v.property u.property)
    (Propagator.flow_cancel hc u.property v.property)
  intro x
  exact (LinearPath.of_classical h.positive.le hc
    (Propagator.flow_deriv hc u.property x)).restrict u.property v.property

theorem CommonGrowth.separation (hG : CommonGrowth (samples U V P) g a b K)
    (h : Regular S U) (hx : Trajectory S U X) (hy : Trajectory S U Y)
    (ha : a ∈ Icc 0 S) (hb : b ∈ Icc a S)
    (hP : ∀ t ∈ Icc a b, Convex ℝ (P t))
    (hX : ∀ t ∈ Icc a b, X t ∈ P t) (hY : ∀ t ∈ Icc a b, Y t ∈ P t) :
    normE (X b-Y b) * g a ≤ K * g b * normE (X a-Y a) := by
  have ht := Icc_subset_Icc ha.1 hb.2
  have hb' := ht (right_mem_Icc.mpr hb.1)
  refine hG.difference hb.1 hP hX hY ?_ (fun t h' x _ => h.differentiable _ (ht h') x)
    (ac_sub (trajectory_ac h hx) ha hb') (ac_sub (trajectory_ac h hy) ha hb')
    (trajectory_ae hx ht) (trajectory_ae hy ht)
  intro t h'
  exact h.derivative.comp (continuousOn_const.prodMk continuousOn_id)
    (fun _ _ => ⟨ht h',trivial⟩)

end GsqgSingular.OldFlow
end
