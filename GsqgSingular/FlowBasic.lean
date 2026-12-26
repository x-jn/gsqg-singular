/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/Transport.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0. -/
module

public import GsqgSingular.Lifetime
public import GsqgSingular.Quotient
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Calculus.TangentCone.Prod

@[expose] public section

/-!
# Trajectories of a smooth periodic velocity on a closed time interval

The characteristics in ou:local and ou:main are constructed for the actual
lifted velocity of any closed solution. Periodic bounds put the whole time
interval in the Picard–Lindelöf domain, even when starting at the final time.
-/

noncomputable section
namespace GsqgSingular.TorusFlow

open MeasureTheory Set Filter
open scoped ContDiff ENNReal NNReal Topology

variable {α s t S : ℝ} {θ : Path} {u : Velocity} {f : Field} {X Y : ℝ → Point}

def Trajectory (S : ℝ) (u : Velocity) (X : ℝ → Point) : Prop :=
  ∀ t ∈ Icc 0 S, HasDerivWithinAt X (u t (X t)) (Icc 0 S) t

abbrev Slab (S : ℝ) := Icc 0 S ×ˢ (univ : Set Point)

/-- Time continuity suffices. Both the velocity and its spatial differential
are continuous jointly in the two variables. -/
structure Regular (S : ℝ) (u : Velocity) : Prop where
  positive : 0 < S
  continuous : ContinuousOn u.uncurry (Slab S)
  differentiable : ∀ t ∈ Icc 0 S, Differentiable ℝ (u t)
  derivative : ContinuousOn (fun p : ℝ × Point => fderiv ℝ (u p.1) p.2) (Slab S)
  periodic : ∀ t ∈ Icc 0 S, Periodic (u t)

theorem of_smooth (hS : 0 < S) (hc : ContDiffOn ℝ ∞ u.uncurry (Slab S))
    (hp : ∀ t ∈ Icc 0 S, Periodic (u t)) : Regular S u :=
  ⟨hS, hc.continuousOn, fun t ht => (hc.comp_contDiff
    ((contDiff_const (c := t)).prodMk contDiff_id) (fun _ => ⟨ht,trivial⟩)).differentiable
    (by simp), (ContDiffOn.fderiv_right (n := ∞) (f := u) isOpen_univ hc).continuousOn, hp⟩

theorem of_solves (h : Solves α f S θ u) : Regular S u :=
  of_smooth h.positive h.velocitySmooth h.velocityPeriodic

theorem compact_bound {E : Type*} [NormedAddCommGroup E] {v : ℝ → Point → E}
    (hc : ContinuousOn (Function.uncurry v) (Icc 0 S ×ˢ (univ : Set Point)))
    (hp : ∀ r ∈ Icc 0 S, Periodic (v r)) :
    ∃ C : ℝ≥0, ∀ r ∈ Icc 0 S, ∀ x, ‖v r x‖ ≤ C := by
  obtain ⟨K, hk⟩ := (isCompact_Icc.prod Gradient.cell_compact).bddAbove_image
    (hc.norm.mono (prod_mono_right (subset_univ cell)))
  refine ⟨K.toNNReal, fun r hr x => ?_⟩
  obtain ⟨y, hy, k, rfl⟩ := Quotient.exists_cell x
  rw [hp r hr]
  exact le_trans (hk ⟨(r,y), ⟨hr,hy⟩, rfl⟩) (Real.le_coe_toNNReal K)

theorem uniform_lipschitz (h : Regular S u) :
    ∃ K : ℝ≥0, ∀ r ∈ Icc 0 S, LipschitzWith K (u r) := by
  obtain ⟨K, hK⟩ := compact_bound (v := fun r => fderiv ℝ (u r)) h.derivative
    (fun r hr => Quotient.periodic_fderiv (h.periodic r hr))
  exact ⟨K, fun r hr => lipschitzWith_of_nnNorm_fderiv_le
    (h.differentiable r hr) (fun x => hK r hr x)⟩

/-- There is a trajectory through every point at every reference time. -/
theorem exists_trajectory (h : Regular S u) (hs : s ∈ Icc 0 S) (x : Point) :
    ∃ X, X s = x ∧ Trajectory S u X := by
  obtain ⟨K, hK⟩ := uniform_lipschitz h
  obtain ⟨L, hL⟩ := compact_bound h.continuous h.periodic
  have hp : IsPicardLindelof u ⟨s,hs⟩ x (L * S.toNNReal) 0 L K := by
    refine ⟨fun r hr => (hK r hr).lipschitzOnWith,
      fun z _ => h.continuous.uncurry_right z trivial,
      fun r hr z _ => hL r hr z, ?_⟩
    change (L : ℝ) * max (S - s) (s - 0) ≤ (↑(L * S.toNNReal) : ℝ) - ↑(0 : ℝ≥0)
    rw [NNReal.coe_mul, Real.coe_toNNReal S h.positive.le, NNReal.coe_zero, sub_zero, sub_zero]
    exact mul_le_mul_of_nonneg_left (max_le (sub_le_self _ hs.1) hs.2) L.coe_nonneg
  exact hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

theorem trajectory_unique (h : Regular S u) (hs : s ∈ Icc 0 S)
    (hX : Trajectory S u X) (hY : Trajectory S u Y) (he : X s = Y s) :
    EqOn X Y (Icc 0 S) := by
  obtain ⟨K, hK⟩ := uniform_lipschitz h
  have hXC := HasDerivWithinAt.continuousOn hX
  have hYC := HasDerivWithinAt.continuousOn hY
  have h1 : Icc 0 s ⊆ Icc 0 S := Icc_subset_Icc_right hs.2
  have h2 : Icc s S ⊆ Icc 0 S := Icc_subset_Icc_left hs.1
  rw [← Icc_union_Icc_eq_Icc hs.1 hs.2]
  refine EqOn.union ?_ ?_
  · exact ODE_solution_unique_of_mem_Icc_left (s := fun _ => univ) (v := u)
      (fun r hr => (hK r (h1 (Ioc_subset_Icc_self hr))).lipschitzOnWith)
      (hXC.mono h1)
      (fun r hr => (hX r (h1 (Ioc_subset_Icc_self hr))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨hr.1, hr.2.trans hs.2⟩))
      (fun _ _ => trivial) (hYC.mono h1)
      (fun r hr => (hY r (h1 (Ioc_subset_Icc_self hr))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨hr.1, hr.2.trans hs.2⟩))
      (fun _ _ => trivial) he
  · exact ODE_solution_unique_of_mem_Icc_right (s := fun _ => univ) (v := u)
      (fun r hr => (hK r (h2 (Ico_subset_Icc_self hr))).lipschitzOnWith)
      (hXC.mono h2)
      (fun r hr => (hX r (h2 (Ico_subset_Icc_self hr))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨hs.1.trans hr.1, hr.2⟩))
      (fun _ _ => trivial) (hYC.mono h2)
      (fun r hr => (hY r (h2 (Ico_subset_Icc_self hr))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨hs.1.trans hr.1, hr.2⟩))
      (fun _ _ => trivial) he

/-- Chain rule on the cylinder. The derivative at an endpoint is one-sided. -/
theorem passive_along (hS : 0 < S)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry θ) (Icc 0 S ×ˢ (univ : Set Point)))
    (hp : ∀ r ∈ Icc 0 S, ∀ x, HasDerivWithinAt (fun z => θ z x)
      (-(fderiv ℝ (θ r) x (u r x))) (Icc 0 S) r) (hX : Trajectory S u X)
    (ht : t ∈ Icc 0 S) : HasDerivWithinAt (fun r => θ r (X r)) 0 (Icc 0 S) t := by
  let A := Icc 0 S ×ˢ (univ : Set Point)
  let D := fderivWithin ℝ (Function.uncurry θ) A (t, X t)
  have hD : HasFDerivWithinAt (Function.uncurry θ) D A (t, X t) :=
    (hs.differentiableOn (by simp) (t, X t) ⟨ht, trivial⟩).hasFDerivWithinAt
  have htime : D (1,0) = -fderiv ℝ (θ t) (X t) (u t (X t)) := by
    have hp₀ : HasDerivWithinAt (fun r => θ r (X t)) (D (1,0)) (Icc 0 S) t :=
      hD.comp_hasDerivWithinAt (l := Function.uncurry θ) (l' := D) (t := A) t
        ((hasDerivWithinAt_id t (Icc 0 S)).prodMk (hasDerivWithinAt_const t (Icc 0 S) (X t)))
        (fun _ hx => ⟨hx, trivial⟩)
    exact (hp₀.derivWithin (uniqueDiffOn_Icc hS _ ht)).symm.trans
      ((hp _ ht _).derivWithin (uniqueDiffOn_Icc hS _ ht))
  have hspace : D (0, u t (X t)) = fderiv ℝ (θ t) (X t) (u t (X t)) := by
    have hp : HasFDerivAt (θ t)
        (D.comp ((0 : Point →L[ℝ] ℝ).prod (.id ℝ Point))) (X t) :=
      hD.comp_hasFDerivAt (X t)
        ((hasFDerivAt_const (𝕜 := ℝ) t (X t)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (X t)))
        (Eventually.of_forall fun _ => ⟨ht, trivial⟩)
    rw [hp.fderiv]
    rfl
  have hz : D (1, u t (X t)) = 0 := by
    rw [show (1, u t (X t)) = (1, (0 : Point)) + ((0 : ℝ), u t (X t)) by simp,
      map_add, htime, hspace, neg_add_cancel]
  have hd := hD.comp_hasDerivWithinAt (l := Function.uncurry θ) (l' := D) (t := A) t ((hasDerivWithinAt_id t (Icc 0 S)).prodMk (hX t ht))
    (fun _ hx => ⟨hx, trivial⟩)
  rw [hz] at hd
  exact hd

theorem along_derivative (h : Solves α f S θ u) (hX : Trajectory S u X)
    (ht : t ∈ Icc 0 S) : HasDerivWithinAt (fun r => θ r (X r)) 0 (Icc 0 S) t :=
  passive_along h.positive h.smooth h.transport hX ht

theorem transported (h : Solves α f S θ u) (hX : Trajectory S u X)
    (ht : t ∈ Icc 0 S) : θ t (X t) = f (X 0) := by
  have he := (convex_Icc (0 : ℝ) S).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => θ r (X r)) (f' := fun _ => (0 : ℝ))
    (C := 0) (fun _ hr => along_derivative h hX hr)
    (by simp) (left_mem_Icc.mpr h.positive.le) ht
  simpa [h.initial, sub_eq_zero] using he


/-- A genuine two-time flow on periodic lifts. Its inverse is the same flow
with the time arguments interchanged. -/
def tracePath (h : Regular S u) (a : Icc 0 S) (x : Point) : ℝ → Point :=
  (exists_trajectory h a.property x).choose

theorem trace_start (h : Regular S u) (a : Icc 0 S) (x : Point) :
    tracePath h a x a = x :=
  (exists_trajectory h a.property x).choose_spec.1

theorem trace_solves (h : Regular S u) (a : Icc 0 S) (x : Point) :
    Trajectory S u (tracePath h a x) :=
  (exists_trajectory h a.property x).choose_spec.2

theorem trace_comp (h : Regular S u) (a b c : Icc 0 S) (x : Point) :
    tracePath h b (tracePath h a x b) c = tracePath h a x c :=
  trajectory_unique h b.property (trace_solves h b _) (trace_solves h a _)
    (trace_start h b _) c.property

def flow (h : Regular S u) (a b : Icc 0 S) : Point ≃ Point where
  toFun x := tracePath h a x b
  invFun x := tracePath h b x a
  left_inv x := (trace_comp h a b a x).trans (trace_start h a x)
  right_inv x := (trace_comp h b a b x).trans (trace_start h b x)

theorem flow_trans (h : Regular S u) (a b c : Icc 0 S) (x : Point) :
    flow h b c (flow h a b x) = flow h a c x :=
  trace_comp h a b c x

theorem flow_lattice (h : Regular S u) (a b : Icc 0 S) (x : Point) (k : Mode) :
    flow h a b (x + lattice k) = flow h a b x + lattice k := by
  have hZ : Trajectory S u (fun r => tracePath h a x r + lattice k) := by
    intro r hr
    rw [h.periodic r hr]
    exact (trace_solves h a x r hr).add_const _
  exact trajectory_unique h a.property (trace_solves h a _) hZ
    (by rw [trace_start, trace_start]) b.property

theorem flow_zero (h : Regular S u) (a b : Icc 0 S)
    (h0 : ∀ r ∈ Icc 0 S, u r 0 = 0) : flow h a b 0 = 0 := by
  have hZ : Trajectory S u (fun _ => 0) := by
    intro r hr
    rw [h0 r hr]
    exact hasDerivWithinAt_const _ _ _
  exact trajectory_unique h a.property (trace_solves h a _) hZ
    (trace_start h a 0) b.property

theorem flow_odd (h : Regular S u) (a b : Icc 0 S)
    (ho : ∀ r ∈ Icc 0 S, ∀ x, u r (-x) = -u r x) (x : Point) :
    flow h a b (-x) = -flow h a b x := by
  have hZ : Trajectory S u (fun r => -tracePath h a x r) := by
    intro r hr
    rw [ho r hr]
    exact (trace_solves h a x r hr).neg
  exact trajectory_unique h a.property (trace_solves h a _) hZ
    (by rw [trace_start, trace_start]) b.property

theorem flow_identity (h : Regular S u) (a : Icc 0 S) (x : Point) :
    flow h a a x = x := trace_start h a x

theorem flow_symm (h : Regular S u) (a b : Icc 0 S) :
    (flow h a b).symm = flow h b a := rfl

theorem flow_transport (h : Solves α f S θ u) (a b : Icc 0 S) (x : Point) :
    θ b (flow (of_solves h) a b x) = θ a x := by
  refine (transported h (trace_solves (of_solves h) a x) b.property).trans ?_
  simpa only [trace_start] using (transported h (trace_solves (of_solves h) a x) a.property).symm

theorem pullback (h : Solves α f S θ u) (a b : Icc 0 S) :
    θ b = θ a ∘ (flow (of_solves h) a b).symm :=
  funext fun x => (flow_transport h b a x).symm

theorem passive_pullback (h : Regular S u) (a b : Icc 0 S)
    {q : Path} (hs : ContDiffOn ℝ ∞ (Function.uncurry q) (Icc 0 S ×ˢ (univ : Set Point)))
    (hp : ∀ r ∈ Icc 0 S, ∀ x, HasDerivWithinAt (fun z => q z x)
      (-(fderiv ℝ (q r) x (u r x))) (Icc 0 S) r) :
    q b = q a ∘ (flow h a b).symm := by
  funext x
  have he := (convex_Icc (0 : ℝ) S).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => q r (tracePath h b x r)) (f' := fun _ => (0 : ℝ))
    (C := 0) (fun _ hr => passive_along h.positive hs hp (trace_solves h b x) hr)
    (by simp) a.property b.property
  change q b x = q a (tracePath h b x a)
  simpa only [trace_start, zero_mul, norm_le_zero_iff, sub_eq_zero] using he

end GsqgSingular.TorusFlow
