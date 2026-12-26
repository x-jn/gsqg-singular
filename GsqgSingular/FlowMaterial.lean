/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FlowDependence

@[expose] public section

/-!
# Material equation for time-continuous velocities

The passive solution along the inverse flow is differentiable in time
even when the velocity is not. Freeze the spatial derivative at the
observation point, estimate a spatial increment uniformly in nearby
times and use the equation for a forward characteristic.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Asymptotics

namespace GsqgSingular.TorusFlow

variable {S t α : ℝ} {u v : Velocity} {q : Path} {g f : Field} {X : ℝ → Point}

/-- Differentiating in time without prior time regularity of the observable. -/
theorem material_of_spatial
    (hq : Family (fun r : Icc 0 S => q r))
    (hX : Trajectory S u X) (ht : t ∈ Icc 0 S)
    (hconst : ∀ r ∈ Icc 0 S, q r (X r) = q t (X t)) :
    HasDerivWithinAt (fun r => q r (X t)) (-(fderiv ℝ (q t) (X t) (u t (X t))))
      (Icc 0 S) t := by
  let L := fderiv ℝ (q t) (X t)
  have hc : ContinuousOn (fun z : ℝ × Point => fderiv ℝ (q z.1) z.2) (Slab S) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hq.deriv.continuous.comp
      ((continuous_subtypeVal.fst.subtype_mk (fun z => z.property.1)).prodMk
        continuous_subtypeVal.snd)
  have hrem : (fun r => q r (X r) - q r (X t) - L (X r - X t))
      =o[𝓝[Icc 0 S] t] fun r => X r - X t := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := Metric.continuousWithinAt_iff.mp
      (hc (t,X t) ⟨ht,trivial⟩) ε hε
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t hδ),
      (hX t ht).continuousWithinAt.preimage_mem_nhdsWithin (ball_mem_nhds (X t) hδ)]
      with r hr hrt hXr
    have hs (z) (_ : z ∈ ball (X t) δ) :
        HasFDerivWithinAt (q r) (fderiv ℝ (q r) z) (ball (X t) δ) z :=
      ((hq.slice ⟨r,hr⟩).differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt
    have hb (z : Point) (hz : z ∈ ball (X t) δ) : ‖fderiv ℝ (q r) z - L‖ ≤ ε := by
      rw [← dist_eq_norm]
      refine (hd (x := (r,z)) ⟨hr,trivial⟩ ?_).le
      rw [Prod.dist_eq]
      exact max_lt hrt hz
    exact (convex_ball _ _).norm_image_sub_le_of_norm_hasFDerivWithin_le' hs hb
      (mem_ball_self hδ) hXr
  have hR := hrem.trans_isBigO (hX t ht).differentiableWithinAt.isBigO_sub
  have hD : HasDerivWithinAt (L ∘ X) (L (u t (X t))) (Icc 0 S) t :=
    L.hasFDerivAt.comp_hasDerivWithinAt t (hX t ht)
  refine HasDerivWithinAt.of_isLittleO (((hR.add hD.isLittleO).neg_left).congr' ?_
    EventuallyEq.rfl)
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp only [Function.comp_apply, hconst r hr, map_sub, smul_neg, L]
  abel

theorem passive_spatial {h : Regular S u} (hc : Family (fun r : Icc 0 S => u r))
    (hg : ContDiff ℝ ∞ g) :
    Family (fun r : Icc 0 S => passive h g r) := by
  have hU : VelocityFamily S (fun _ : Unit => u) := hc.reindex continuous_snd
  have hm := family_passive (fun _ : Unit => h) hU (Family.constant hg)
  exact hm.reindex (a := fun r : Icc 0 S => ((),r)) (continuous_const.prodMk continuous_id)

/-- Genuine transport on the whole closed interval with only continuous
time dependence of all spatial derivatives of the velocity. -/
theorem passive_material (h : Regular S u) (hc : Family (fun r : Icc 0 S => u r))
    (hg : ContDiff ℝ ∞ g) (ht : t ∈ Icc 0 S) (x : Point) :
    HasDerivWithinAt (fun r => passive h g r x)
      (-(fderiv ℝ (passive h g t) x (u t x))) (Icc 0 S) t := by
  obtain ⟨Y,rfl,hY⟩ := exists_trajectory h ht x
  refine material_of_spatial (q := passive h g) (passive_spatial hc hg) hY ht ?_
  intro r hr
  exact (passive_trace h g hY hr).trans (passive_trace h g hY ht).symm

/-- Equivalent lifts on the slab give the very same two-time map. -/
theorem flow_congr (h : Regular S u) (k : Regular S v) (he : EqOn u v (Icc 0 S))
    (a b : Icc 0 S) : flow h a b = flow k a b := by
  apply Equiv.ext
  intro x
  have hX : Trajectory S u (tracePath k a x) := by
    intro r hr
    rw [he hr]
    exact trace_solves k a x r hr
  exact trajectory_unique h a.property (trace_solves h a x) hX
    ((trace_start h a x).trans (trace_start k a x).symm) b.property

theorem passive_congr (h : Regular S u) (k : Regular S v) (he : EqOn u v (Icc 0 S))
    (ht : t ∈ Icc 0 S) (g : Field) : passive h g t = passive k g t := by
  rw [passive, passive, back_eq _ ht, back_eq _ ht, flow_congr h k he]
  rfl

section Domain
open SmoothStability
variable {θ : Path}

/-- Evaluation on an arbitrary classical solution. Uniqueness of the PDE
identifies the chosen velocity on the slab and ODE uniqueness identifies
its flow there. -/
theorem activeFlow_eq (hα : 1 < α) (hu : α ≤ 2) (f : domain α S)
    (h : Solves α f.val.val S θ u) (a b : Icc 0 S) (x : Point) :
    x + vector (activeFlow hα hu S f (a,b)) x = TorusFlow.flow (of_solves h) a b x := by
  rw [activeFlow_apply, flow_congr _ (of_solves h)
    (Stability.unique_closed hα hu (solves f) h).2]

theorem activePassive_eq (hα : 1 < α) (hu : α ≤ 2) (f : domain α S)
    (h : Solves α f.val.val S θ u) (g : Smooth) (b : Icc 0 S) :
    (activePassive hα hu S (f,g) b).val = passive (of_solves h) g.val b :=
  passive_congr _ _ (Stability.unique_closed hα hu (solves f) h).2 b.property g.val

end Domain
end GsqgSingular.TorusFlow
