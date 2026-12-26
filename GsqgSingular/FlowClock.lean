/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FlowUniform
public import GsqgSingular.ClockVelocity

@[expose] public section

/-!
# Clocked characteristics of the physical solution

All data and clock readings are allowed, even when the requested horizon
exceeds the physical lifespan. The continuous maps give the periodic
displacements and the passively transported profiles. Both use one and the
same physical flow at the two corresponding physical times.
-/

noncomputable section
open Set
namespace GsqgSingular.Clock
open SmoothStability TorusFlow

variable {α T R t : ℝ} (hα : 1 < α) (hu : α ≤ 2) (B : ℝ) (hT : 0 < T)
  {f : Smooth} {θ : Path} {u : Velocity}

/-- Spatial displacement of the two-time clocked flow. -/
def displacementHistory : C(Smooth, C(Times T, Smooth × Smooth)) :=
  (flowMap hT).comp (advectionHistory hα hu B T)

/-- The clocked flow is an equivalence on the periodic lift. -/
def clockFlow (f : Smooth) (a b : Icc 0 T) : Point ≃ Point :=
  flow (lift_regular hT (advectionHistory hα hu B T f)) a b

theorem displacementHistory_eq (f : Smooth) (a b : Icc 0 T) (x : Point) :
    x + TorusFlow.vector (displacementHistory hα hu B hT f (a,b)) x =
      clockFlow hα hu B hT f a b x :=
  flowMap_apply hT (advectionHistory hα hu B T f) a b x

theorem clockFlow_trans (f : Smooth) (a b c : Icc 0 T) (x : Point) :
    clockFlow hα hu B hT f b c (clockFlow hα hu B hT f a b x) =
      clockFlow hα hu B hT f a c x :=
  flow_trans _ _ _ _ _

theorem clockFlow_lattice (f : Smooth) (a b : Icc 0 T) (x : Point) (k : Mode) :
    clockFlow hα hu B hT f a b (x + lattice k) = clockFlow hα hu B hT f a b x + lattice k :=
  flow_lattice _ _ _ _ _

theorem lifted_eq (f : Smooth) (ht : t ∈ Icc 0 T) (x : Point) :
    lift hT (advectionHistory hα hu B T f) t x =
      (factor B (transported hα hu B f t))⁻¹ • physicalVelocity hα hu B f t x := by
  rw [lift_eq hT _ ⟨t,ht⟩]
  exact advectionHistory_eq hα hu B f ⟨t,ht⟩ x

/-- A physical characteristic composed with the inverse clock solves
the characteristic equation for the slowed down velocity. -/
theorem trajectory_sigma (h : Solves α f.val R θ u) (hs : sigma hα hu B f T ≤ R)
    {X : ℝ → Point} (hX : Trajectory R u X) :
    Trajectory T (lift hT (advectionHistory hα hu B T f)) (X ∘ sigma hα hu B f) := by
  intro t ht
  have hm := sigma_mapsTo hα hu B hs
  rw [lifted_eq hα hu B hT f ht]
  have hv : physicalVelocity hα hu B f t = u (sigma hα hu B f t) :=
    funext (vector_eq hα hu B h (hm ht).2)
  rw [hv]
  exact (hX _ (hm ht)).scomp t (sigma_derivative hα hu B f ht) hm

def physicalTime (hs : sigma hα hu B f T ≤ R) (a : Icc 0 T) : Icc 0 R :=
  ⟨sigma hα hu B f a, sigma_mapsTo hα hu B hs a.property⟩

/-- The equality covers forward and backward characteristics. -/
theorem clockFlow_physical (h : Solves α f.val R θ u) (hs : sigma hα hu B f T ≤ R)
    (a b : Icc 0 T) :
    clockFlow hα hu B hT f a b =
      flow (of_solves h) (physicalTime hα hu B hs a) (physicalTime hα hu B hs b) := by
  apply Equiv.ext
  intro x
  let k := lift_regular hT (advectionHistory hα hu B T f)
  let r := physicalTime hα hu B hs a
  have hX := trajectory_sigma hα hu B hT h hs (trace_solves (of_solves h) r x)
  exact trajectory_unique k a.property (trace_solves k a x) hX
    ((trace_start k a x).trans (trace_start (of_solves h) r x).symm) b.property

theorem clockFlow_jacobian (f : Smooth) (a b : Icc 0 T) :
    FlowJacobian.UnitJacobian (clockFlow hα hu B hT f a b) := by
  have hs := sigma_mem hα hu B f T
  obtain ⟨R,hR,hr⟩ := later hα hu hs
  rw [clockFlow_physical hα hu B hT (solves hα hu hR (hs.1.trans_lt hr)) hr.le]
  exact FlowJacobian.flow_jacobian (solves hα hu hR (hs.1.trans_lt hr)) _ _

theorem clockFlow_odd (hf : ∀ x, f.val (-x) = f.val x) (a b : Icc 0 T) (x : Point) :
    clockFlow hα hu B hT f a b (-x) = -clockFlow hα hu B hT f a b x := by
  have hs := sigma_mem hα hu B f T
  obtain ⟨R,hR,hr⟩ := later hα hu hs
  rw [clockFlow_physical hα hu B hT (solves hα hu hR (hs.1.trans_lt hr)) hr.le]
  exact FlowReflection.flow_reflect hα hu (solves hα hu hR (hs.1.trans_lt hr)) hf _ _ _

/-- An all-data continuous path of smooth periodic profiles. -/
def passiveHistory : C(Smooth × Smooth, C(Icc (0:ℝ) T, Smooth)) :=
  (passiveMap hT).comp ⟨_, ((advectionHistory hα hu B T).continuous.comp continuous_fst).prodMk
    continuous_snd⟩

/-- Its realization as an ordinary time-dependent scalar. -/
def clockPassive (f g : Smooth) : Path :=
  passive (lift_regular hT (advectionHistory hα hu B T f)) g.val

theorem passiveHistory_eq (f g : Smooth) (a : Icc 0 T) :
    (passiveHistory hα hu B hT (f,g) a).val = clockPassive hα hu B hT f g a := rfl

theorem clockPassive_initial (f g : Smooth) : clockPassive hα hu B hT f g 0 = g.val :=
  passive_initial _ _

theorem clockPassive_pullback (f g : Smooth) (a : Icc 0 T) :
    clockPassive hα hu B hT f g a = g.val ∘ clockFlow hα hu B hT f a
      ⟨0, left_mem_Icc.mpr hT.le⟩ := by
  rw [clockPassive, passive, back_eq _ a.property]
  rfl

theorem clockPassive_transport (f g : Smooth) (ht : t ∈ Icc 0 T) (x : Point) :
    HasDerivWithinAt (fun r => clockPassive hα hu B hT f g r x)
      (-(fderiv ℝ (clockPassive hα hu B hT f g t) x
        ((factor B (transported hα hu B f t))⁻¹ • physicalVelocity hα hu B f t x)))
      (Icc 0 T) t := by
  rw [← lifted_eq hα hu B hT f ht]
  exact passive_material _ (Family.reindex (lift_family hT)
    (a := fun t => (advectionHistory hα hu B T f,t)) (continuous_const.prodMk continuous_id))
    g.regular.1 ht x

theorem clockPassive_physical (h : Solves α f.val R θ u) (hs : sigma hα hu B f T ≤ R)
    (g : Smooth) (ht : t ∈ Icc 0 T) :
    clockPassive hα hu B hT f g t = passive (of_solves h) g.val (sigma hα hu B f t) := by
  have hz : physicalTime hα hu B hs ⟨0,left_mem_Icc.mpr hT.le⟩ = start (of_solves h) :=
    Subtype.ext (sigma_zero hα hu B f)
  rw [clockPassive_pullback hα hu B hT f g ⟨t,ht⟩,
    clockFlow_physical hα hu B hT h hs, hz, passive, back_eq _ (sigma_mapsTo hα hu B hs ht)]
  rfl

theorem clockPassive_datum (f g : Smooth) (hg : mean g.val = 0) (ht : t ∈ Icc 0 T) :
    Datum (clockPassive hα hu B hT f g t) := by
  have hs := sigma_mem hα hu B f T
  obtain ⟨R,hR,hr⟩ := later hα hu hs
  have h := solves hα hu hR (hs.1.trans_lt hr)
  rw [clockPassive_physical hα hu B hT h hr.le g ht]
  exact FlowTorus.passive_datum h ⟨g.regular,hg⟩ ⟨_,sigma_mapsTo hα hu B hr.le ht⟩

theorem clockPassive_even (g : Smooth) (hf : ∀ x, f.val (-x) = f.val x)
    (hg : ∀ x, g.val (-x) = g.val x) (ht : t ∈ Icc 0 T) (x : Point) :
    clockPassive hα hu B hT f g t (-x) = clockPassive hα hu B hT f g t x := by
  rw [clockPassive_pullback hα hu B hT f g ⟨t,ht⟩, Function.comp_apply, Function.comp_apply,
    clockFlow_odd hα hu B hT hf, hg]

theorem clockPassive_active (f : Smooth) (ht : t ∈ Icc 0 T) :
    clockPassive hα hu B hT f f t = transported hα hu B f t := by
  have hs := sigma_mem hα hu B f T
  obtain ⟨R,hR,hr⟩ := later hα hu hs
  have h := solves hα hu hR (hs.1.trans_lt hr)
  rw [clockPassive_physical hα hu B hT h hr.le f ht]
  exact (active_eq h (sigma_mapsTo hα hu B hr.le ht)).symm

/-- A centered sum of arbitrary cardinality is reconstructed by the same
clocked characteristic map, with no interchange of limits or derivatives. -/
theorem clockPassive_sum {ι : Type*} {a : ι → ℝ} {g : ι → Smooth} {c : ℝ}
    (hs : ∀ y, HasSum (fun i => a i * (g i).val y) (f.val y + c))
    (ht : t ∈ Icc 0 T) (x : Point) :
    HasSum (fun i => a i * clockPassive hα hu B hT f (g i) t x)
      (transported hα hu B f t x + c) := by
  rw [← clockPassive_active hα hu B hT f ht]
  exact hs (back (lift_regular hT (advectionHistory hα hu B T f)) t x)

/-- Compatibility with an arbitrary true solution on a possibly shorter
prefix. No bound on the later clocked history is needed. -/
theorem clockFlow_agrees (h : Solves α f.val R θ u)
    (hB : ∀ r ∈ Icc 0 R, h4 (θ r) ≤ B) (hR : R ≤ T) (a b : Icc 0 R) :
    clockFlow hα hu B hT f ⟨a, a.property.1, a.property.2.trans hR⟩
      ⟨b, b.property.1, b.property.2.trans hR⟩ = flow (of_solves h) a b := by
  apply Equiv.ext
  intro x
  let k := lift_regular hT (advectionHistory hα hu B T f)
  let s : Icc 0 T := ⟨a,a.property.1,a.property.2.trans hR⟩
  have hsub : Icc 0 R ⊆ Icc 0 T := Icc_subset_Icc_right hR
  obtain ⟨_, he, hv⟩ := agrees hα hu B h hB
  have hX : Trajectory R u (tracePath k s x) := by
    intro r hr
    have hd := (trace_solves k s x r (hsub hr)).mono hsub
    rw [lifted_eq hα hu B hT f (hsub hr), he hr, hv hr, factor_eq_one (hB r hr),
      inv_one, one_smul] at hd
    exact hd
  exact trajectory_unique (of_solves h) a.property hX (trace_solves (of_solves h) a x)
    ((trace_start k s x).trans (trace_start (of_solves h) a x).symm) b.property

theorem clockPassive_agrees (h : Solves α f.val R θ u)
    (hB : ∀ r ∈ Icc 0 R, h4 (θ r) ≤ B) (hR : R ≤ T) (g : Smooth) :
    EqOn (clockPassive hα hu B hT f g) (passive (of_solves h) g.val) (Icc 0 R) := by
  intro t ht
  rw [clockPassive_pullback hα hu B hT f g ⟨t,ht.1,ht.2.trans hR⟩,
    passive, back_eq _ ht]
  exact congrArg (fun e : Point ≃ Point => g.val ∘ e)
    (clockFlow_agrees hα hu B hT h hB hR ⟨t,ht⟩ (start (of_solves h)))

/-- Physical joint regularity and unscaled transport on any prefix
that stays below threshold, including its right endpoint. -/
theorem clockPassive_prefix (hR : 0 < R) (hr : R ≤ T)
    (hB : ∀ r ∈ Icc 0 R, h4 (transported hα hu B f r) ≤ B) (g : Smooth) :
    UniformDecay.Regular R (clockPassive hα hu B hT f g) ∧
      ∀ t ∈ Icc 0 R, ∀ x, HasDerivWithinAt (fun s => clockPassive hα hu B hT f g s x)
        (-(fderiv ℝ (clockPassive hα hu B hT f g t) x (physicalVelocity hα hu B f t x)))
        (Icc 0 R) t := by
  have h := (true_prefix hα hu B hR hB).2.2
  have he := clockPassive_agrees hα hu B hT h hB hr g
  have hc := passive_regular (of_solves h) h.velocitySmooth g.regular
  refine ⟨⟨hR, hc.smooth.congr fun p hp => congrFun (he hp.1) p.2, ?_⟩, ?_⟩
  · intro t ht
    rw [he ht]
    exact hc.periodic t ht
  · intro t ht x
    have hd := (clockPassive_transport hα hu B hT f g ⟨ht.1,ht.2.trans hr⟩ x).mono
      (Icc_subset_Icc_right hr)
    rw [factor_eq_one (hB t ht), inv_one, one_smul] at hd
    exact hd

end GsqgSingular.Clock
