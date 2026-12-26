/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FlowFamily
public import GsqgSingular.SmoothTopology

@[expose] public section

/-!
# Uniform smooth topology for the lifted flow and the transported profiles

The displacement of a lifted flow is periodic, hence belongs componentwise
to the usual space of smooth periodic fields. Its dependence on a continuous
velocity path is continuous uniformly over both endpoint times and with
every number of spatial derivatives. The same holds for passive transport
as a function of both the velocity and the initial profile.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace GsqgSingular.TorusFlow
open SmoothStability

variable {P : Type*} [TopologicalSpace P] {S α : ℝ} {F : P → Smooth}

theorem continuous_evaluation : Continuous (fun z : Smooth × Point => z.1.val z.2) := by
  rw [continuous_iff_continuousAt]
  intro z
  have h₁ := (((continuous_observe 4).comp continuous_fst).continuousAt (x := z)).tendsto
  have h₂ := ((z.1.regular.1.continuous.comp continuous_snd).continuousAt (x := z)).tendsto
  have ha := (tendsto_const_nhds (x := 1 + Wiener.embedding)).mul
    (h₁.dist (tendsto_const_nhds (x := observe z.1 4)))
  have hb := ha.add (h₂.dist (tendsto_const_nhds (x := z.1.val z.2)))
  simp only [Function.comp_apply, dist_self, mul_zero, add_zero] at hb
  refine tendsto_iff_dist_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall fun _ => _root_.dist_nonneg) ?_)
  exact Eventually.of_forall fun w => (dist_triangle _ (z.1.val w.2) _).trans
    (add_le_add (pointwise_dist z.1 w.1 w.2) le_rfl)

private def covector (z : ℝ × ℝ) : Point →L[ℝ] ℝ :=
  z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem covector_eq (D : Point →L[ℝ] ℝ) : covector (D (1,0),D (0,1)) = D := by
  apply ContinuousLinearMap.ext
  intro x
  have he : x.1 • ((1,0) : Point) + x.2 • ((0,1) : Point) = x := by ext <;> simp
  have h := congrArg D he
  rw [map_add, map_smul, map_smul] at h
  change D (1,0) * x.1 + D (0,1) * x.2 = D x
  simpa only [smul_eq_mul, mul_comm] using h

theorem family_of_continuous (h : Continuous F) : Family (fun p => (F p).val) := by
  intro n
  induction n generalizing F with
  | zero =>
    exact Jets.zero (fun p => (F p).regular.1)
      (continuous_evaluation.comp ((h.comp continuous_fst).prodMk continuous_snd))
  | succ n ih =>
    refine Jets.succ (fun p => (F p).regular.1)
      (continuous_evaluation.comp ((h.comp continuous_fst).prodMk continuous_snd)) ?_
    have hx := ih (continuous_dx.comp h)
    have hy := ih (continuous_dy.comp h)
    have hc : ContDiff ℝ ∞ covector :=
      (contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)
    have he : (fun p => fderiv ℝ (F p).val) = fun p =>
        covector ∘ (fun x => ((dx (F p)).val x,(dy (F p)).val x)) :=
      funext fun p => funext fun x => (covector_eq _).symm
    rw [he]
    exact (hx.prod hy).post (fun _ _ => hc.contDiffAt)

theorem continuous_of_family (h : Family (fun p => (F p).val)) : Continuous F := by
  apply continuous_iff_jet.mpr
  intro w
  induction w generalizing F with
  | nil =>
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact h.continuous.comp (continuous_fst.prodMk continuous_snd.subtypeVal)
  | cons b w ih =>
    simp only [Spatial.jet_cons]
    apply ih (F := fun p => Spatial.diff b (F p))
    let ev : (Point →L[ℝ] ℝ) → ℝ := fun D => D (Spatial.dir b)
    have hc : ContDiff ℝ ∞ ev := contDiff_id.clm_apply contDiff_const
    exact h.deriv.post hc

/-- The parameter topology is continuity of all scalar spatial derivatives
uniformly on one square. -/
theorem continuous_iff_family : Continuous F ↔ Family (fun p => (F p).val) :=
  ⟨family_of_continuous, continuous_of_family⟩

/-- The space of continuous paths into pairs of smooth periodic fields. -/
abbrev Velocities (S : ℝ) := C(Icc (0:ℝ) S, Smooth × Smooth)

def vector (w : Smooth × Smooth) (x : Point) : Point := (w.1.val x,w.2.val x)

theorem family_vector {V : P → Smooth × Smooth} (h : Continuous V) :
    Family (fun p => vector (V p)) :=
  (family_of_continuous h.fst).prod (family_of_continuous h.snd)

/-- The extension of a path away from the time interval has no influence
on the flow. Here the nearest endpoint is used. -/
def lift (hS : 0 < S) (w : Velocities S) : Velocity :=
  fun t => vector (w (projIcc _ _ hS.le t))

theorem lift_eq (hS : 0 < S) (w : Velocities S) (t : Icc 0 S) :
    lift hS w t = vector (w t) := by
  rw [lift, projIcc_of_mem _ t.property]

theorem lift_family (hS : 0 < S) : VelocityFamily S (lift hS) := by
  have he : (fun z : Velocities S × Icc 0 S => lift hS z.1 z.2) =
      fun z => vector (z.1 z.2) := funext fun z => lift_eq _ _ _
  unfold VelocityFamily
  rw [he]
  exact family_vector (continuous_fst.eval continuous_snd)

theorem lift_regular (hS : 0 < S) (w : Velocities S) : Regular S (lift hS w) := by
  have hc : Family (lift hS w) := family_vector (w.continuous.comp continuous_projIcc)
  refine ⟨hS, hc.continuous.continuousOn, fun t _ => (hc.slice t).differentiable (by simp),
    hc.deriv.continuous.continuousOn, ?_⟩
  intro t _ x k
  exact Prod.ext ((w (projIcc _ _ hS.le t)).1.regular.2 x k)
    ((w (projIcc _ _ hS.le t)).2.regular.2 x k)

section TwoTimes
abbrev Times (S : ℝ) := Icc (0:ℝ) S × Icc (0:ℝ) S

variable {U : P → Velocity}

def displacement (h : ∀ p, Regular S (U p)) (p : P) (z : Times S) (x : Point) :=
  TorusFlow.flow (h p) z.1 z.2 x - x

omit [TopologicalSpace P] in
theorem displacement_periodic (h : ∀ p, Regular S (U p)) (p : P) (z : Times S) :
    Periodic (displacement h p z) := by
  intro x k
  rw [displacement, flow_lattice, add_sub_add_right_eq_sub]
  rfl

theorem family_displacement (h : ∀ p, Regular S (U p)) (hc : VelocityFamily S U) :
    Family (fun z : P × Times S => displacement h z.1 z.2) := by
  have hv : VelocityFamily S (fun z : P × Times S => U z.1) :=
    hc.reindex (a := fun z : (P × Times S) × Icc 0 S => (z.1.1,z.2))
      (continuous_fst.fst.prodMk continuous_snd)
  have hd := family_flow (fun z : P × Times S => h z.1) hv continuous_snd.fst continuous_snd.snd
  exact (hd.prod (Family.constant contDiff_id)).post (g := fun z : Point × Point => z.1 - z.2)
    (contDiff_fst.sub contDiff_snd)

/-- A periodic representation of both coordinates of the displacement. -/
def smoothDisplacement (h : ∀ p, Regular S (U p)) (hc : VelocityFamily S U)
    (z : P × Times S) : Smooth × Smooth :=
  (⟨fun x => (displacement h z.1 z.2 x).1, ((family_displacement h hc).slice z).fst,
    fun x k => congrArg Prod.fst (displacement_periodic h z.1 z.2 x k)⟩,
   ⟨fun x => (displacement h z.1 z.2 x).2, ((family_displacement h hc).slice z).snd,
    fun x k => congrArg Prod.snd (displacement_periodic h z.1 z.2 x k)⟩)

theorem continuous_displacement (h : ∀ p, Regular S (U p)) (hc : VelocityFamily S U) :
    Continuous (smoothDisplacement h hc) := by
  have hd := family_displacement h hc
  exact Continuous.prodMk (continuous_of_family (F := fun z => (smoothDisplacement h hc z).1)
    (hd.post contDiff_fst)) (continuous_of_family (F := fun z => (smoothDisplacement h hc z).2)
    (hd.post contDiff_snd))

/-- Continuous dependence on the velocity uniformly over both endpoint times,
with the full smooth topology in space. -/
def flowMap (hS : 0 < S) : C(Velocities S, C(Times S, Smooth × Smooth)) :=
  ContinuousMap.curry ⟨_, continuous_displacement (lift_regular hS) (lift_family hS)⟩

theorem flowMap_apply (hS : 0 < S) (w : Velocities S) (a b : Icc 0 S) (x : Point) :
    x + vector (flowMap hS w (a,b)) x = TorusFlow.flow (lift_regular hS w) a b x :=
  add_sub_cancel _ _

end TwoTimes

section Passive
variable {U : P → Velocity}

/-- The transported profile as a path of genuine smooth periodic fields. -/
def smoothPassive (h : ∀ p, Regular S (U p)) (hc : VelocityFamily S U) (hF : Continuous F)
    (z : P × Icc 0 S) : Smooth :=
  ⟨passive (h z.1) (F z.1).val z.2,
    (family_passive h hc (family_of_continuous hF)).slice z,
    passive_periodic (h z.1) (F z.1).regular.2 z.2.property⟩

theorem continuous_passive (h : ∀ p, Regular S (U p)) (hc : VelocityFamily S U)
    (hF : Continuous F) : Continuous (smoothPassive h hc hF) :=
  continuous_of_family (family_passive h hc (family_of_continuous hF))

theorem VelocityFamily.reindex {Q : Type*} [TopologicalSpace Q] (hc : VelocityFamily S U)
    {a : Q → P} (ha : Continuous a) : VelocityFamily S (fun q => U (a q)) :=
  Family.reindex hc (a := fun z : Q × Icc 0 S => (a z.1,z.2))
    ((ha.comp continuous_fst).prodMk continuous_snd)

/-- Uniform smooth transport operator for a prescribed velocity. -/
def passiveMap (hS : 0 < S) : C(Velocities S × Smooth, C(Icc (0:ℝ) S, Smooth)) :=
  ContinuousMap.curry ⟨_, continuous_passive (fun p => lift_regular hS p.1)
    (VelocityFamily.reindex (a := @Prod.fst (Velocities S) Smooth) (lift_family hS) continuous_fst) continuous_snd⟩

theorem passiveMap_apply (hS : 0 < S) (w : Velocities S) (g : Smooth) (t : Icc 0 S) :
    (passiveMap hS (w,g) t).val = passive (lift_regular hS w) g.val t := rfl

end Passive

section Active

theorem active_family (hα : 1 < α) (hu : α ≤ 2) (S : ℝ) :
    VelocityFamily S (velocity (α := α) (S := S)) := by
  let V (z : domain α S × Icc 0 S) := velocityFlow hα hu S z.1 z.2
  have hV : Continuous V := ((velocityFlow hα hu S).continuous.comp continuous_fst).eval continuous_snd
  have he : (fun z : domain α S × Icc 0 S => velocity z.1 z.2) = fun z => vector (V z) := by
    funext z x
    exact (velocityFlow_eq hα hu z.1 (solves z.1) z.2 x).symm
  unfold VelocityFamily
  rw [he]
  exact family_vector hV

/-- Dependence on the active initial datum on the open domain of smooth survival. -/
def activeFlow (hα : 1 < α) (hu : α ≤ 2) (S : ℝ) :
    C(domain α S, C(Times S, Smooth × Smooth)) :=
  ContinuousMap.curry ⟨_, continuous_displacement (fun p => of_solves (solves p))
    (active_family hα hu S)⟩

theorem activeFlow_apply (hα : 1 < α) (hu : α ≤ 2) (f : domain α S)
    (a b : Icc 0 S) (x : Point) :
    x + vector (activeFlow hα hu S f (a,b)) x = TorusFlow.flow (of_solves (solves f)) a b x :=
  add_sub_cancel _ _

/-- A passive strip may vary simultaneously with the active datum. -/
def activePassive (hα : 1 < α) (hu : α ≤ 2) (S : ℝ) :
    C(domain α S × Smooth, C(Icc (0:ℝ) S, Smooth)) :=
  ContinuousMap.curry ⟨_, continuous_passive (fun p => of_solves (solves p.1))
    (VelocityFamily.reindex (a := @Prod.fst (domain α S) Smooth) (active_family hα hu S)
      continuous_fst) continuous_snd⟩

theorem activePassive_apply (hα : 1 < α) (hu : α ≤ 2) (f : domain α S)
    (g : Smooth) (t : Icc 0 S) :
    (activePassive hα hu S (f,g) t).val = passive (of_solves (solves f)) g.val t := rfl

end Active
end GsqgSingular.TorusFlow
