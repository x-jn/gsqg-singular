/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/FlowJacobian.lean and Gsqg/FrozenTransport.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0. -/
module

public import GsqgSingular.FlowSmooth
public import GsqgSingular.UniformDecay

@[expose] public section

/-!
# Smooth passive transport on a closed time interval

The inverse characteristic map takes each point back to its label at
time zero. Composition with one and the same map transports arbitrary
periodic profiles and all sums that converge pointwise in the labels.
The transport equation holds with the one-sided time derivative at each face.
-/

noncomputable section
namespace GsqgSingular.TorusFlow

open Set Filter
open scoped ContDiff Topology

variable {α S t : ℝ} {f g : Field} {θ : Path} {u : Velocity} {X : ℝ → Point}

def start (h : Regular S u) : Icc 0 S := ⟨0,left_mem_Icc.mpr h.positive.le⟩

def path (h : Regular S u) (p : ℝ × Point) : ℝ → Point :=
  if hp : p.1 ∈ Icc 0 S then tracePath h ⟨p.1,hp⟩ p.2 else 0

def back (h : Regular S u) : Velocity := fun r x => path h (r,x) 0

theorem back_eq (h : Regular S u) (ht : t ∈ Icc 0 S) :
    back h t = flow h ⟨t,ht⟩ (start h) := by
  funext x
  simp only [back,path,dite_eq_left ht]
  rfl

theorem back_zero (h : Regular S u) : back h 0 = id := by
  funext x
  rw [back_eq h (left_mem_Icc.mpr h.positive.le)]
  exact trace_start h (start h) x

theorem back_smooth (h : Regular S u) (hu : ContDiffOn ℝ ∞ u.uncurry (Slab S)) :
    ContDiffOn ℝ ∞ (back h).uncurry (Slab S) := by
  refine FlowSmooth.flow_joint (X := path h) (a := Prod.fst) (b := fun _ => 0)
    h.positive hu h.periodic ?_ contDiffOn_fst contDiffOn_const (fun _ h => h.1)
    (fun _ _ => left_mem_Icc.mpr h.positive.le) (contDiffOn_snd.congr ?_)
  · intro p hp
    rw [path, dite_eq_left hp.1]
    exact trace_solves h _ _
  · intro p hp
    rw [path, dite_eq_left hp.1]
    exact trace_start h ⟨p.1,hp.1⟩ _

theorem back_trace (h : Regular S u) (hX : Trajectory S u X)
    (ht : t ∈ Icc 0 S) : back h t (X t) = X 0 := by
  rw [back_eq h ht]
  exact trajectory_unique h ht (trace_solves h ⟨t,ht⟩ _) hX (trace_start h _ _)
    (left_mem_Icc.mpr h.positive.le)

/-- The transport equation follows by differentiating the constant trace
along a characteristic through the target point, also at time zero. -/
theorem transport_of_constant {θ : Path} (h : UniformDecay.Regular S θ) (ht : t ∈ Icc 0 S)
    (hX : Trajectory S u X) (hc : ∀ r ∈ Icc 0 S, θ r (X r) = θ 0 (X 0)) :
    HasDerivWithinAt (fun r => θ r (X t)) (-(fderiv ℝ (θ t) (X t) (u t (X t)))) (Icc 0 S) t := by
  let D := fderivWithin ℝ θ.uncurry (Slab S) (t,X t)
  have hD : HasFDerivWithinAt θ.uncurry D (Slab S) (t,X t) :=
    (h.smooth.differentiableOn (by simp) (t,X t) ⟨ht,trivial⟩).hasFDerivWithinAt
  have hspace : D (0,u t (X t)) = fderiv ℝ (θ t) (X t) (u t (X t)) := by
    have hp : HasFDerivAt (θ t)
        (D.comp ((0 : Point →L[ℝ] ℝ).prod (.id ℝ Point))) (X t) :=
      hD.comp_hasFDerivAt (X t)
        ((hasFDerivAt_const (𝕜 := ℝ) t (X t)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (X t)))
        (Eventually.of_forall fun _ => ⟨ht, trivial⟩)
    rw [hp.fderiv]
    rfl
  have hpath : HasDerivWithinAt (fun r => θ r (X r)) (D (1,u t (X t))) (Icc 0 S) t :=
    hD.comp_hasDerivWithinAt (l := θ.uncurry) (l' := D) (t := Slab S) t
      ((hasDerivWithinAt_id t (Icc 0 S)).prodMk (hX t ht)) (fun _ hr => ⟨hr,trivial⟩)
  have hz : D (1,u t (X t)) = 0 := by
    have hzero : HasDerivWithinAt (fun r => θ r (X r)) 0 (Icc 0 S) t :=
      (hasDerivWithinAt_const t (Icc 0 S) (θ 0 (X 0))).congr_of_mem hc ht
    exact (hpath.derivWithin (uniqueDiffOn_Icc h.positive _ ht)).symm.trans
      (hzero.derivWithin (uniqueDiffOn_Icc h.positive _ ht))
  rw [show (1,u t (X t)) = (1, (0:Point)) + ((0:ℝ),u t (X t)) by simp,
    map_add, hspace] at hz
  rw [← eq_neg_of_add_eq_zero_left hz]
  exact hD.comp_hasDerivWithinAt (l := θ.uncurry) (l' := D) (t := Slab S) t
    ((hasDerivWithinAt_id t (Icc 0 S)).prodMk (hasDerivWithinAt_const t (Icc 0 S) (X t)))
    (fun _ hr => ⟨hr,trivial⟩)

/-- Pull back the initial profile by the inverse flow. -/
def passive (h : Regular S u) (g : Field) : Path := fun r => g ∘ back h r

theorem passive_initial (h : Regular S u) (g : Field) : passive h g 0 = g := by
  rw [passive, back_zero]
  rfl

theorem passive_trace (h : Regular S u) (g : Field) (hX : Trajectory S u X)
    (ht : t ∈ Icc 0 S) : passive h g t (X t) = g (X 0) :=
  congrArg g (back_trace h hX ht)

theorem passive_periodic (h : Regular S u) (hg : Periodic g) (ht : t ∈ Icc 0 S) :
    Periodic (passive h g t) := by
  intro x k
  simp only [passive, Function.comp_apply, back_eq h ht, flow_lattice]
  exact hg _ _

theorem passive_even (h : Regular S u) (hg : ∀ x, g (-x) = g x)
    (ho : ∀ r ∈ Icc 0 S, ∀ x, u r (-x) = -u r x) (ht : t ∈ Icc 0 S) (x : Point) :
    passive h g t (-x) = passive h g t x := by
  simp only [passive, Function.comp_apply, back_eq h ht, flow_odd h _ _ ho, hg]

theorem passive_regular (h : Regular S u) (hu : ContDiffOn ℝ ∞ u.uncurry (Slab S))
    (hg : SmoothPeriodic g) : UniformDecay.Regular S (passive h g) :=
  ⟨h.positive, hg.1.comp_contDiffOn (back_smooth h hu),
    fun _ ht => passive_periodic h hg.2 ht⟩

theorem passive_transport (h : Regular S u) (hu : ContDiffOn ℝ ∞ u.uncurry (Slab S))
    (hg : SmoothPeriodic g) (ht : t ∈ Icc 0 S) (x : Point) :
    HasDerivWithinAt (fun r => passive h g r x)
      (-(fderiv ℝ (passive h g t) x (u t x))) (Icc 0 S) t := by
  obtain ⟨Y,rfl,hY⟩ := exists_trajectory h ht x
  refine transport_of_constant (passive_regular h hu hg) ht hY (fun r hr => ?_)
  rw [passive_initial]
  exact passive_trace h g hY hr

theorem active_eq (h : Solves α f S θ u) (ht : t ∈ Icc 0 S) :
    θ t = passive (of_solves h) f t := by
  funext x
  obtain ⟨Y,rfl,hY⟩ := exists_trajectory (of_solves h) ht x
  exact (transported h hY ht).trans (passive_trace (of_solves h) f hY ht).symm

/-- Arbitrary convergent scalar decompositions are transported by the
same velocity, including the constant subtracted for the zero mean. -/
theorem transport_sum {ι : Type*} {q : ι → Field} {a : ι → ℝ} {c : ℝ}
    (h : Solves α f S θ u) (hs : ∀ y, HasSum (fun i => a i * q i y) (f y + c))
    (ht : t ∈ Icc 0 S) (x : Point) :
    HasSum (fun i => a i * passive (of_solves h) (q i) t x) (θ t x + c) := by
  rw [active_eq h ht]
  exact hs (back (of_solves h) t x)

end GsqgSingular.TorusFlow
