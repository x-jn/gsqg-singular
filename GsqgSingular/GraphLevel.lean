/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/LevelGraph.lean and
   Gsqg/MovingJoin.lean, commit 5315524442723829cee65b04dccfa85617ac1f0a.
   CC BY 4.0. The singular-range estimates allow 1/16 displacements and
   the two plateau bounds do not assume reflection symmetry. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Topology.Algebra.Indicator
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import GsqgSingular.FlowImplicit
public import GsqgSingular.Spec
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

/-!
# Vertical level sets and transport (nl:level)

On one of the two closed bands, write `H(u,y) = Y - Z(t,λ(t) X,y)`
for the displacement at the physical point `u = (t,X,Y)`. The condition
in the indicator is precisely `H(u,y) < y`. We extend H in the y variable
by constants to find the inverse, but differentiate this extension only
at interior labels. At the two edges the density is zero and a first-order
bound for the inverse suffices. No differentiability of the clipped inverse
at an edge is required.
-/

noncomputable section

namespace GsqgSingular.GraphLevel

open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal Topology ContDiff

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {s : Set X} {a b : ℝ} {u : X} {p : ℝ → ℝ}

/-- One active interval. The derivative bound concerns only the last variable. -/
structure Sheet (s : Set X) (a b : ℝ) where
  le : a ≤ b
  H : X × ℝ → ℝ
  A : X × ℝ → X × ℝ →L[ℝ] ℝ
  smooth : ContinuousOn A (s ×ˢ Icc a b)
  deriv : ∀ x ∈ s ×ˢ Icc a b, HasFDerivWithinAt H (A x) (s ×ˢ Icc a b) x
  K : ℝ≥0
  small : K < 1
  bound : ∀ x ∈ s ×ˢ Icc a b, ‖(A x).comp (inr ℝ X ℝ)‖ ≤ K

/-- The actual profile as an integral, with density extended by zero. -/
def levels (H : X × ℝ → ℝ) (p : ℝ → ℝ) (x : X) : ℝ :=
  ∫ y, {y | H (x,y) < y}.indicator p y

/-- The one-dimensional primitive in the level-set identity. -/
def tail (p : ℝ → ℝ) (y : ℝ) : ℝ := ∫ z in Ioi y, p z

theorem tail_deriv (hp : Integrable p) (hc : Continuous p) (y : ℝ) :
    HasDerivAt (tail p) (-p y) y := by
  have he : tail p = fun x ↦ tail p y - ∫ z in y..x, p z := by
    ext x
    unfold tail
    rw [← intervalIntegral.integral_Ioi_sub_Ioi' hp.integrableOn hp.integrableOn, sub_sub_cancel]
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable y y) (hc.stronglyMeasurable.stronglyMeasurableAtFilter)
      hc.continuousAt).const_sub _

namespace Sheet

variable (B : Sheet s a b)

def clip (y : ℝ) : ℝ := projIcc a b B.le y

theorem clip_mem (y : ℝ) : B.clip y ∈ Icc a b :=
  (projIcc a b B.le y).property

theorem clip_eq {y : ℝ} (hy : y ∈ Icc a b) : B.clip y = y := by
  simp [clip, projIcc_of_mem _ hy]

def extH (x : X × ℝ) : ℝ := B.H (x.1, B.clip x.2)

theorem lip (hu : u ∈ s) :
    LipschitzOnWith B.K (fun y ↦ B.H (u,y)) (Icc a b) := by
  refine (convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
    (f' := fun y ↦ (B.A (u,y)).comp (inr ℝ X ℝ)) ?_ ?_
  · intro y hy
    exact (B.deriv (u,y) ⟨hu,hy⟩).comp y (hasFDerivAt_prodMk_right u y).hasFDerivWithinAt
      (fun _ hz ↦ ⟨hu,hz⟩)
  · intro y hy
    exact B.bound (u,y) ⟨hu,hy⟩

theorem contract (hu : u ∈ s) : ContractingWith B.K (fun y ↦ B.extH (u,y)) := by
  refine ⟨B.small, LipschitzWith.of_dist_le_mul fun y z ↦ ?_⟩
  apply ((B.lip hu).dist_le_mul _ (B.clip_mem y) _ (B.clip_mem z)).trans
  apply mul_le_mul_of_nonneg_left _ B.K.coe_nonneg
  have h := (LipschitzWith.projIcc B.le).dist_le_mul y z
  rw [NNReal.coe_one, one_mul] at h
  exact h

def invY (x : X) : ℝ := by
  classical
  exact if h : x ∈ s then ContractingWith.fixedPoint _ (B.contract h) else 0

theorem fixed (hu : u ∈ s) : B.extH (u, B.invY u) = B.invY u := by
  unfold invY
  rw [dite_eq_left hu]
  exact (B.contract hu).fixedPoint_isFixedPt

theorem inverse_iff (hu : u ∈ s) {y : ℝ} (hy : y ∈ Icc a b) :
    B.H (u,y) = y ↔ B.invY u = y := by
  have e : B.extH (u,y) = B.H (u,y) := by simp [extH, B.clip_eq hy]
  rw [← e]
  constructor
  · intro h
    exact (B.contract hu).fixedPoint_unique' (B.fixed hu) h
  · rintro rfl
    exact B.fixed hu

/-- Strict monotonicity, quantitatively, of the displaced vertical coordinate. -/
theorem lower (hu : u ∈ s) {y z : ℝ} (hyz : y ≤ z) :
    (1 - (B.K : ℝ)) * (z-y) ≤ z - B.extH (u,z) - (y - B.extH (u,y)) := by
  have h := (B.contract hu).2.dist_le_mul z y
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyz)] at h
  linarith [(abs_le.mp h).2]

theorem strict (hu : u ∈ s) : StrictMono (fun y ↦ y - B.extH (u,y)) := by
  intro y z hyz
  exact sub_pos.mp <| (mul_pos (sub_pos.mpr (show (B.K : ℝ) < 1 by exact_mod_cast B.small))
    (sub_pos.mpr hyz)).trans_le (B.lower hu hyz.le)

theorem threshold_iff (hu : u ∈ s) {y : ℝ} (hy : y ∈ Icc a b) :
    B.H (u,y) < y ↔ B.invY u < y := by
  conv_rhs => rw [← (B.strict hu).lt_iff_lt]
  rw [B.fixed hu, sub_self, sub_pos]
  simp [extH, B.clip_eq hy]

theorem levels_eq (hu : u ∈ s) (hp : ∀ y, y ∉ Icc a b → p y = 0) :
    levels B.H p u = tail p (B.invY u) := by
  unfold tail levels
  rw [← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ Icc a b
  · simp only [indicator, mem_ofPred_eq, mem_Ioi, B.threshold_iff hu hy]
  · simp [indicator, hp y hy]

/-- At the displaced level one recovers the primitive of p exactly. -/
theorem level_identity (hu : u ∈ s) {y : ℝ} (hy : y ∈ Icc a b)
    (h : B.H (u,y) = y) (hp : ∀ z, z ∉ Icc a b → p z = 0) :
    levels B.H p u = tail p y := by
  rw [B.levels_eq hu hp, (B.inverse_iff hu hy).mp h]

/-- First-order control at *every* point, including a moving endpoint. -/
theorem inverse_order (hu : u ∈ s) :
    (fun v ↦ B.invY v - B.invY u) =O[𝓝[s] u] (fun v ↦ v - u) := by
  let y := B.clip (B.invY u)
  have hd : HasFDerivWithinAt (fun v ↦ B.H (v,y))
      ((B.A (u,y)).comp (inl ℝ X ℝ)) s u :=
    (B.deriv _ ⟨hu, B.clip_mem _⟩).comp u (hasFDerivAt_prodMk_left u y).hasFDerivWithinAt
      (fun _ hv ↦ ⟨hv,B.clip_mem _⟩)
  refine (Asymptotics.IsBigO.of_bound (1 - (B.K : ℝ))⁻¹ ?_).trans hd.isBigO_sub
  filter_upwards [eventually_mem_nhdsWithin] with v hv
  have h := (B.contract hv).dist_le_of_fixedPoint (B.invY u) (y := B.invY v) (B.fixed hv)
  rw [dist_comm, dist_comm (B.invY u), dist_eq_norm, dist_eq_norm, div_eq_inv_mul] at h
  have he : B.H (u,y) = B.invY u := B.fixed hu
  rw [he]
  exact h

theorem inv_cont (hu : u ∈ s) : ContinuousWithinAt B.invY s u := by
  have h : Tendsto (fun v ↦ B.invY v - B.invY u) (𝓝[s] u) (𝓝 0) :=
    (B.inverse_order hu).trans_tendsto (by
      simpa using (tendsto_id (x := 𝓝 u)).sub_const u |>.mono_left (nhdsWithin_le_nhds (s := s)))
  change Tendsto B.invY (𝓝[s] u) (𝓝 (B.invY u))
  simpa using h.add_const (B.invY u)

/-- The linearization field is evaluated at a clipped label, so that it
remains continuous even across endpoints. -/
def lin (x : X) := B.A (x,B.clip (B.invY x))

theorem unit_lin (hu : u ∈ s) :
    IsUnit (1 - (B.lin u).comp (inr ℝ X ℝ)) :=
  IsUnit.one_sub_of_norm_lt_one ((B.bound (u,B.clip (B.invY u))
    ⟨hu, B.clip_mem _⟩).trans_lt (by exact_mod_cast B.small))

theorem lin_cont : ContinuousOn B.lin s := by
  have h : ContinuousOn B.invY s := fun x hx ↦ B.inv_cont hx
  have hclip : Continuous B.clip :=
    continuous_subtypeVal.comp (LipschitzWith.projIcc B.le).continuous
  exact B.smooth.comp (continuousOn_id.prodMk (hclip.comp_continuousOn h))
    (fun x hx ↦ ⟨hx,B.clip_mem _⟩)

theorem inverse_deriv (hu : u ∈ s) (hy : B.invY u ∈ interior (Icc a b)) :
    HasFDerivWithinAt B.invY (FlowImplicit.linearization (B.lin u)) s u := by
  apply FlowImplicit.derivative_of_linearization (H := B.extH) hu _
    B.small (fun _ hx ↦ (B.contract hx).2) (fun _ hx ↦ B.fixed hx)
    (FlowImplicit.linearization_eq (B.unit_lin hu))
  have hyd : B.invY u ∈ Icc a b := interior_subset hy
  have hlocal : ∀ᶠ w : X × ℝ in 𝓝[s ×ˢ (univ : Set ℝ)] (u,B.invY u), w.2 ∈ Icc a b :=
    (continuous_snd.continuousWithinAt.eventually (mem_interior_iff_mem_nhds.mp hy))
  have hd := B.deriv (u,B.invY u) ⟨hu,hyd⟩
  rw [lin, B.clip_eq hyd]
  refine (hd.mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [eventually_mem_nhdsWithin, hlocal] with w hw hl
    exact ⟨hw.1,hl⟩
  · filter_upwards [hlocal] with w hw
    simp [extH,B.clip_eq hw]
  · simp [extH,B.clip_eq hyd]

/-- A zero density at an endpoint kills the first-order variation of the
clipped inverse, which need not itself be differentiable. -/
theorem tail_flat (hu : u ∈ s) (hp : Integrable p) (hc : Continuous p)
    (hz : p (B.invY u) = 0) :
    HasFDerivWithinAt (tail p ∘ B.invY) (0 : X →L[ℝ] ℝ) s u := by
  have hd := tail_deriv hp hc (B.invY u)
  rw [hz, neg_zero] at hd
  have h : HasFDerivAt (tail p) (0 : ℝ →L[ℝ] ℝ) (B.invY u) := by
    simpa using hd.hasFDerivAt
  apply HasFDerivWithinAt.of_isLittleO
  simpa [Function.comp_def] using
    (h.isLittleO.comp_tendsto (B.inv_cont hu).tendsto).trans_isBigO (B.inverse_order hu)

def differential (p : ℝ → ℝ) (x : X) : X →L[ℝ] ℝ :=
  (-p (B.invY x)) • FlowImplicit.linearization (B.lin x)

/-- Differentiate the indicator integral, including both plateau edges. -/
theorem levels_deriv (hu : u ∈ s) (hp : Integrable p) (hc : Continuous p)
    (hsupp : ∀ y, y ∉ interior (Icc a b) → p y = 0) :
    HasFDerivWithinAt (levels B.H p) (B.differential p u) s u := by
  have he : EqOn (levels B.H p) (tail p ∘ B.invY) s :=
    fun _ hx ↦ B.levels_eq hx (fun y hy ↦ hsupp y (fun h ↦ hy (interior_subset h)))
  refine HasFDerivWithinAt.congr' ?_ he hu
  by_cases h : B.invY u ∈ interior (Icc a b)
  · exact (tail_deriv hp hc _).comp_hasFDerivWithinAt u (B.inverse_deriv hu h)
  · rw [differential, hsupp _ h, neg_zero, zero_smul]
    exact B.tail_flat hu hp hc (hsupp _ h)

theorem levels_C1 (hs : UniqueDiffOn ℝ s) (hp : Integrable p) (hc : Continuous p)
    (hsupp : ∀ y, y ∉ interior (Icc a b) → p y = 0) :
    ContDiffOn ℝ 1 (levels B.H p) s := by
  have hlin : ContDiffOn ℝ (0 : ℕ) B.lin s := contDiffOn_zero.mpr B.lin_cont
  have h := (FlowImplicit.smooth_linearization hlin (fun _ hx ↦ B.unit_lin hx)).continuousOn
  have hinv : ContinuousOn B.invY s := fun _ hx ↦ B.inv_cont hx
  rw [← zero_add (1 : ℕ∞ω), contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hs]
  exact ⟨by simp, B.differential p,
    contDiffOn_zero.mpr ((hc.comp_continuousOn hinv).neg.smul h),
    fun _ hx ↦ B.levels_deriv hx hp hc hsupp⟩

/-- If the material velocity is tangent to the moving graph, the integral
is transported at the given point. Off the image of the active interval the
condition is empty and the derivative is zero. -/
theorem tangent (hu : u ∈ s) (hsupp : ∀ y, y ∉ interior (Icc a b) → p y = 0)
    {v : X} (h : ∀ y ∈ interior (Icc a b), B.H (u,y) = y → B.A (u,y) (v,0) = 0) :
    B.differential p u v = 0 := by
  by_cases hy : B.invY u ∈ interior (Icc a b)
  · have hyd := interior_subset hy
    have he := h _ hy ((B.inverse_iff hu hyd).mpr rfl)
    simp [differential, FlowImplicit.linearization, lin, B.clip_eq hyd, he]
  · simp [differential, hsupp _ hy]

end Sheet

/-- Space-time points have the order ((time, horizontal), vertical). -/
abbrev Event := (ℝ × ℝ) × ℝ

def shape (I J : Set ℝ) : Set Event := (I ×ˢ univ) ×ˢ J

def cylinder (I : Set ℝ) : Set Event := shape I univ

theorem unique_shape {I J : Set ℝ} (hi : UniqueDiffOn ℝ I) (hj : UniqueDiffOn ℝ J) :
    UniqueDiffOn ℝ (shape I J) := (hi.prod uniqueDiffOn_univ).prod hj

theorem unique_cylinder {I : Set ℝ} (hi : UniqueDiffOn ℝ I) :
    UniqueDiffOn ℝ (cylinder I) := unique_shape hi uniqueDiffOn_univ

variable {I J : Set ℝ} {Z : Event → ℝ} {lam : ℝ → ℝ}

/-- Evaluation at the physical horizontal coordinate. -/
def scaled (lam : ℝ → ℝ) (q : Event × ℝ) : Event :=
  ((q.1.1.1, lam q.1.1.1 * q.1.1.2), q.2)

def H (lam : ℝ → ℝ) (Z : Event → ℝ) (q : Event × ℝ) : ℝ := q.1.2 - Z (scaled lam q)

def W (p lam : ℝ → ℝ) (Z : Event → ℝ) : Event → ℝ := levels (H lam Z) p

/-- Signed density extended by zero off the two closed components. -/
def profile (p g : ℝ → ℝ) (Y : ℝ) : ℝ :=
  ∫ y, {y | Y < g y}.indicator p y

theorem W_eq_profile (p lam : ℝ → ℝ) (Z : Event → ℝ) (t X Y : ℝ) :
    W p lam Z ((t,X),Y) =
      profile p (fun y ↦ y + Z ((t,lam t * X),y)) Y := by
  unfold W levels profile
  have h : {y | H lam Z (((t,X),Y),y) < y} = {y | Y < y + Z ((t,lam t * X),y)} := by
    ext y
    simp [H,scaled,sub_lt_iff_lt_add]
  rw [h]

theorem maps_scaled (lam : ℝ → ℝ) :
    MapsTo (scaled lam) (cylinder I ×ˢ J) (shape I J) :=
  fun _ h ↦ ⟨⟨h.1.1.1, trivial⟩,h.2⟩

theorem H_smooth {n : ℕ∞ω} (hl : ContDiffOn ℝ n lam I) (hZ : ContDiffOn ℝ n Z (shape I J)) :
    ContDiffOn ℝ n (H lam Z) (cylinder I ×ˢ J) := by
  have hl' : ContDiffOn ℝ n (fun q : Event × ℝ ↦ lam q.1.1.1) (cylinder I ×ˢ J) :=
    hl.comp (contDiffOn_fst.fst.fst) (fun _ h ↦ h.1.1.1)
  exact (contDiffOn_fst.snd).sub (hZ.comp
    ((contDiffOn_fst.fst.fst.prodMk (hl'.mul contDiffOn_fst.fst.snd)).prodMk contDiffOn_snd)
    (maps_scaled lam))

/-- Unfold the derivative with respect to all four parameters, including
the derivative of the horizontal scale. -/
theorem H_derivative (hi : UniqueDiffOn ℝ I) (hj : UniqueDiffOn ℝ J)
    (hZ : ContDiffOn ℝ 1 Z (shape I J)) (q : Event × ℝ) (hq : q ∈ cylinder I ×ˢ J)
    {l : ℝ} (hl : HasDerivWithinAt lam l I q.1.1.1) (v : Event × ℝ) :
    fderivWithin ℝ (H lam Z) (cylinder I ×ˢ J) q v =
      v.1.2 - fderivWithin ℝ Z (shape I J) (scaled lam q)
        ((v.1.1.1, lam q.1.1.1 * v.1.1.2 + q.1.1.2 * (l * v.1.1.1)),v.2) := by
  have hq' := (maps_scaled lam hq)
  have d := (hasFDerivWithinAt_id (𝕜 := ℝ) (s := cylinder I ×ˢ J) q)
  have dl := hl.comp_hasFDerivWithinAt q d.fst.fst.fst (fun _ h ↦ h.1.1.1)
  have dz := (hZ.differentiableOn one_ne_zero _ hq').hasFDerivWithinAt
  have de := d.fst.snd.sub (dz.comp q
    ((d.fst.fst.fst.prodMk (dl.mul d.fst.fst.snd)).prodMk d.snd) (maps_scaled lam))
  exact congrArg (fun L : Event × ℝ →L[ℝ] ℝ ↦ L v)
    (de.fderivWithin (((unique_cylinder hi).prod hj) q hq))

/-- The first derivative bound on the graph, before changing horizontal coordinates. -/
def VerticalBound (I J : Set ℝ) (Z : Event → ℝ) (K : ℝ≥0) : Prop :=
  ∀ w ∈ shape I J, ∀ v : ℝ,
    ‖fderivWithin ℝ Z (shape I J) w ((0,0),v)‖ ≤ (K : ℝ) * ‖v‖

/-- A single vertical partial derivative suffices for the bound on the linear map. -/
theorem vertical_of_partial {K : ℝ≥0}
    (hb : ∀ w ∈ shape I J, ‖fderivWithin ℝ Z (shape I J) w ((0,0),1)‖ ≤ K) :
    VerticalBound I J Z K := by
  intro w hw v
  have he : (((0,0),v) : Event) = v • (((0,0),1) : Event) := by
    simp [Prod.smul_mk]
  rw [he, map_smul, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hb w hw) (norm_nonneg _)

/-- Convert the hypotheses on the unscaled graph into a band with a
contracting vertical displacement in physical coordinates. -/
def physicalBand (hi : UniqueDiffOn ℝ I) (hab : a < b)
    (hl : ContDiffOn ℝ 1 lam I) (hZ : ContDiffOn ℝ 1 Z (shape I (Icc a b)))
    {K : ℝ≥0} (hk : K < 1) (hb : VerticalBound I (Icc a b) Z K) :
    Sheet (cylinder I) a b where
  le := hab.le
  H := H lam Z
  A := fderivWithin ℝ (H lam Z) (cylinder I ×ˢ Icc a b)
  smooth := (H_smooth hl hZ).continuousOn_fderivWithin
    ((unique_cylinder hi).prod (uniqueDiffOn_Icc hab)) le_rfl
  deriv := fun _ h ↦ ((H_smooth hl hZ).differentiableOn one_ne_zero _ h).hasFDerivWithinAt
  K := K
  small := hk
  bound := by
    intro q hq
    apply ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg
    intro v
    have h := (hl.differentiableOn one_ne_zero _ hq.1.1.1).hasDerivWithinAt
    rw [comp_apply, inr_apply, H_derivative hi (uniqueDiffOn_Icc hab) hZ q hq h]
    simpa using hb _ (maps_scaled lam hq) v

theorem W_C1 (hi : UniqueDiffOn ℝ I) (hab : a < b)
    (hl : ContDiffOn ℝ 1 lam I) (hZ : ContDiffOn ℝ 1 Z (shape I (Icc a b)))
    {K : ℝ≥0} (hk : K < 1) (hb : VerticalBound I (Icc a b) Z K)
    (hp : Integrable p) (hc : Continuous p)
    (hsupp : ∀ y, y ∉ interior (Icc a b) → p y = 0) :
    ContDiffOn ℝ 1 (W p lam Z) (cylinder I) :=
  (physicalBand hi hab hl hZ hk hb).levels_C1 (unique_cylinder hi) hp hc hsupp

/-- The physical transport direction, including time and the linear drift. -/
def direction (χ β X Y : ℝ) (d : Point →L[ℝ] ℝ) : Event :=
  ((1, 2*χ*X + β*Y - d (0,1)),d (1,0))

theorem split_plane (d : Point →L[ℝ] ℝ) (x y : ℝ) :
    d (x,y) = x * d (1,0) + y * d (0,1) := by
  have he : (x,y) = x • ((1,0) : Point) + y • ((0,1) : Point) := by simp
  rw [he, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem split_graph (d : Event →L[ℝ] ℝ) (x : ℝ) :
    d ((1,x),0) = d ((1,0),0) + x * d ((0,1),0) := by
  have he : (((1,x),0) : Event) = ((1,0),0) + x • (((0,1),0) : Event) := by simp
  rw [he, map_add, map_smul, smul_eq_mul]

/-- Differentiate the bracket by pulling the physical stream function
back along a graph. Only a spatial derivative of the stream is used. -/
theorem along_graph {t x y l β X Y : ℝ} {F : Event →L[ℝ] ℝ}
    {Ψ : Point → ℝ} {d : Point →L[ℝ] ℝ}
    (hd : HasFDerivAt Ψ d (X,Y)) (hl : l ≠ 0) (hx : x = l * X)
    (hy : Y = y + Z ((t,x),y)) (ht : t ∈ I) (hy' : y ∈ J)
    (hz : HasFDerivWithinAt Z F (shape I J) ((t,x),y)) :
    l * deriv (fun r ↦ Ψ (r/l,y + Z ((t,r),y)) - β / 2 * (y + Z ((t,r),y))^2) x =
      d (1,0) + l * F ((0,1),0) * (d (0,1) - β*Y) := by
  have hZ : HasDerivAt (fun r ↦ y + Z ((t,r),y)) (F ((0,1),0)) x :=
    (hz.comp_hasDerivAt (t := shape I J) x
      (((hasDerivAt_const x t).prodMk (hasDerivAt_id' x)).prodMk (hasDerivAt_const x y))
      (Eventually.of_forall (fun _ ↦ ⟨⟨ht,trivial⟩,hy'⟩))).const_add y
  have hψ := hd.comp_hasDerivAt_of_eq x (((hasDerivAt_id' x).div_const l).prodMk hZ)
    (show (X,Y) = (x/l,y + Z ((t,x),y)) by rw [hy, hx, mul_div_cancel_left₀ _ hl])
  have hs := (hψ.sub ((hZ.pow 2).const_mul (β/2))).deriv
  simp only [Pi.pow_apply] at hs
  change l * deriv ((Ψ ∘ (fun r ↦ (r/l, y + Z ((t,r),y)))) -
    (fun r ↦ β/2 * (y + Z ((t,r),y))^2)) x = _
  rw [hs, split_plane, hy]
  norm_num
  field_simp
  ring

/-- Tangency in physical coordinates. This is the sign-sensitive cancellation
between the rescaling, the linear shear, and the Hamiltonian vector field. -/
theorem tangency {t X Y y χ β : ℝ} {d : Point →L[ℝ] ℝ}
    (hi : UniqueDiffOn ℝ I) (hj : UniqueDiffOn ℝ J)
    (hZ : ContDiffOn ℝ 1 Z (shape I J)) (ht : t ∈ I) (hy : y ∈ J)
    (hl : HasDerivWithinAt lam (-2*χ*lam t) I t)
    (hlev : let F := fderivWithin ℝ Z (shape I J) ((t,lam t * X),y)
            F ((1,0),0) = d (1,0) + lam t * F ((0,1),0) * (d (0,1) - β*Y)) :
    fderivWithin ℝ (H lam Z) (cylinder I ×ˢ J) (((t,X),Y),y) (direction χ β X Y d,0) = 0 := by
  have hq : (((t,X),Y),y) ∈ cylinder I ×ˢ J := ⟨⟨⟨ht,trivial⟩,trivial⟩,hy⟩
  rw [H_derivative hi hj hZ _ hq hl]
  simp only [direction, scaled, mul_one]
  rw [split_graph]
  dsimp only at hlev
  rw [hlev]
  ring


/-- A scalar velocity in the graph equation is converted to the matching
time component of the joint differential, even at the temporal endpoints. -/
theorem graph_time {t x y r : ℝ} (hi : UniqueDiffOn ℝ I) (ht : t ∈ I)
    (hy : y ∈ J) (hZ : ContDiffOn ℝ 1 Z (shape I J))
    (h : HasDerivWithinAt (fun s ↦ Z ((s,x),y)) r I t) :
    fderivWithin ℝ Z (shape I J) ((t,x),y) ((1,0),0) = r := by
  have hd := (hZ.differentiableOn one_ne_zero ((t,x),y) ⟨⟨ht,trivial⟩,hy⟩).hasFDerivWithinAt
  have h₁ : HasDerivWithinAt (fun s ↦ Z ((s,x),y))
      (fderivWithin ℝ Z (shape I J) ((t,x),y) ((1,0),0)) I t :=
    hd.comp_hasDerivWithinAt (t := shape I J) t
      ((((hasDerivAt_id' t).prodMk (hasDerivAt_const t x)).prodMk
        (hasDerivAt_const t y)).hasDerivWithinAt) (fun _ h' ↦ ⟨⟨h',trivial⟩,hy⟩)
  exact (h₁.derivWithin (hi t ht)).symm.trans (h.derivWithin (hi t ht))

/-- Transport of one component. The graph bracket must be built with
the stream of the *full* two-band solution, not just this component.
The spatial derivative of that stream is only required on the graph image. -/
theorem band_transport {t X Y χ β : ℝ} {d : Point →L[ℝ] ℝ}
    {Ψ : Point → ℝ} {R : ℝ → ℝ → ℝ}
    (hi : UniqueDiffOn ℝ I) (hab : a < b) (ht : t ∈ I)
    (hl : ContDiffOn ℝ 1 lam I) (hl' : HasDerivWithinAt lam (-2*χ*lam t) I t)
    (hl0 : lam t ≠ 0)
    (hZ : ContDiffOn ℝ 1 Z (shape I (Icc a b)))
    {K : ℝ≥0} (hk : K < 1) (hb : VerticalBound I (Icc a b) Z K)
    (hp : Integrable p) (hc : Continuous p)
    (hsupp : ∀ y, y ∉ interior (Icc a b) → p y = 0)
    (hd : ∀ y ∈ Icc a b, Y = y + Z ((t,lam t * X),y) → HasFDerivAt Ψ d (X,Y))
    (hR : ∀ y ∈ Icc a b, R y = fun x ↦
      Ψ (x / lam t,y + Z ((t,x),y)) - β / 2 * (y + Z ((t,x),y))^2)
    (hlev : ∀ x, ∀ y ∈ Icc a b, HasDerivWithinAt (fun r ↦ Z ((r,x),y))
      (lam t * deriv (R y) x) I t) :
    fderivWithin ℝ (W p lam Z) (cylinder I) ((t,X),Y) (direction χ β X Y d) = 0 := by
  let B := physicalBand hi hab hl hZ hk hb
  have hu : ((t,X),Y) ∈ cylinder I := ⟨⟨ht,trivial⟩,trivial⟩
  change fderivWithin ℝ (levels B.H p) (cylinder I) ((t,X),Y) _ = 0
  rw [(B.levels_deriv hu hp hc hsupp).fderivWithin (unique_cylinder hi _ hu)]
  apply B.tangent hu hsupp
  intro y hy he
  have hy' : y ∈ Icc a b := interior_subset hy
  change Y - Z ((t,lam t * X),y) = y at he
  have he' := sub_eq_iff_eq_add.mp he
  have hZ' := (hZ.differentiableOn one_ne_zero ((t,lam t * X),y)
    ⟨⟨ht,trivial⟩,hy'⟩).hasFDerivWithinAt
  apply tangency (β := β) (d := d) hi (uniqueDiffOn_Icc hab) hZ ht hy' hl'
  dsimp only
  rw [graph_time hi ht hy' hZ (hlev _ _ hy'), hR y hy']
  exact along_graph (hd _ hy' he') hl0 rfl he' ht hy' hZ'

/-- The pointwise consequences of graph admissibility on one closed
interval, together with the corresponding part of the signed density. -/
structure Component (I : Set ℝ) (Z : Event → ℝ) (p : ℝ → ℝ) (a b : ℝ) : Prop where
  width : a < b
  range : ∀ y ∈ Icc a b, 9 / 10 ≤ |y| ∧ |y| ≤ 11 / 10
  smooth : ContDiffOn ℝ 1 Z (shape I (Icc a b))
  small : ∀ w ∈ shape I (Icc a b), |Z w| ≤ 1 / 16
  slope : ∀ w ∈ shape I (Icc a b),
    ‖fderivWithin ℝ Z (shape I (Icc a b)) w ((0,0),1)‖ ≤ 1 / 16
  int : Integrable p
  cont : Continuous p
  supp : ∀ y, y ∉ interior (Icc a b) → p y = 0

namespace Component

variable (A : Component I Z p a b)
include A

theorem vertical : VerticalBound I (Icc a b) Z (1/16) := by
  apply vertical_of_partial
  simpa using A.slope

theorem smooth_W (hi : UniqueDiffOn ℝ I) (hl : ContDiffOn ℝ 1 lam I) :
    ContDiffOn ℝ 1 (W p lam Z) (cylinder I) :=
  W_C1 hi A.width hl A.smooth (by norm_num : (1/16 : ℝ≥0) < 1)
    A.vertical A.int A.cont A.supp

theorem image {t x y Y : ℝ} (ht : t ∈ I) (hy : y ∈ Icc a b)
    (he : Y = y + Z ((t,x),y)) :
    3 / 4 < |Y| ∧ |Y| < 5 / 4 := by
  have h := A.small ((t,x),y) ⟨⟨ht,trivial⟩,hy⟩
  obtain ⟨h₁,h₂⟩ := A.range y hy
  have hd := abs_abs_sub_abs_le_abs_sub Y y
  rw [show Y-y = Z ((t,x),y) by rw [he]; ring] at hd
  obtain ⟨hd₁,hd₂⟩ := abs_le.mp (hd.trans h)
  constructor <;> linarith

/-- On the plateaux every derivative vanishes, so values assigned to the
exterior field outside the bands have no effect. -/
theorem outside {t X Y : ℝ} (hi : UniqueDiffOn ℝ I) (hl : ContDiffOn ℝ 1 lam I)
    (ht : t ∈ I) (h : ¬(3 / 4 < |Y| ∧ |Y| < 5 / 4)) :
    fderivWithin ℝ (W p lam Z) (cylinder I) ((t,X),Y) = 0 := by
  let B := physicalBand hi A.width hl A.smooth
    (by norm_num : (1/16 : ℝ≥0) < 1) A.vertical
  have hu : ((t,X),Y) ∈ cylinder I := ⟨⟨ht,trivial⟩,trivial⟩
  change fderivWithin ℝ (levels B.H p) (cylinder I) ((t,X),Y) = 0
  rw [(B.levels_deriv hu A.int A.cont A.supp).fderivWithin (unique_cylinder hi _ hu)]
  apply ContinuousLinearMap.ext
  intro v
  apply B.tangent hu A.supp
  intro y hy he
  change Y - Z ((t,lam t * X),y) = y at he
  exact (h (A.image ht (interior_subset hy) (sub_eq_iff_eq_add.mp he))).elim

end Component

/-- Restrict one signed density to one component. The Fourier estimates
enter only through the size and vertical partial derivative of Z. -/
theorem component_of {J : Set ℝ}
    (hi : UniqueDiffOn ℝ I) (hab : a < b) (hsub : Icc a b ⊆ J)
    (hr : ∀ y ∈ Icc a b, 9 / 10 ≤ |y| ∧ |y| ≤ 11 / 10)
    (hc : Continuous p) (hedge : ∀ y ∈ frontier (Icc a b), p y = 0)
    (hz : ContDiffOn ℝ 1 Z (shape I J))
    (hsmall : ∀ w ∈ shape I J, |Z w| ≤ 1 / 16)
    (hslope : ∀ w ∈ shape I J, ‖fderivWithin ℝ Z (shape I J) w ((0,0),1)‖ ≤ 1 / 16) :
    Component I Z ((Icc a b).indicator p) a b := by
  have h : shape I (Icc a b) ⊆ shape I J := fun _ hw ↦ ⟨hw.1,hsub hw.2⟩
  refine ⟨hab,hr,hz.mono h,fun _ hw ↦ hsmall _ (h hw),?_,?_,hc.indicator hedge,?_⟩
  · intro w hw
    rw [fderivWithin_subset h (unique_shape hi (uniqueDiffOn_Icc hab) _ hw)
      (hz.differentiableOn one_ne_zero _ (h hw))]
    exact hslope _ (h hw)
  · exact (integrable_indicator_iff measurableSet_Icc).mpr hc.integrableOn_Icc
  · intro y hy
    by_cases hy' : y ∈ Icc a b
    · rw [indicator_of_mem hy',hedge _ ⟨subset_closure hy',hy⟩]
    · exact indicator_of_notMem hy' _

def plus (e : ℝ) : Set ℝ := Icc (1-e) (1+e)
def minus (e : ℝ) : Set ℝ := Icc (-1-e) (-1+e)
def bands (e : ℝ) := plus e ∪ minus e

variable {e : ℝ}

/-- The closed bands and the only properties of the profile and the graph
needed to pass from the level equation to the scalar equation. -/
structure Admissible (e : ℝ) (I : Set ℝ) (p : ℝ → ℝ) (Z : Event → ℝ) : Prop where
  positive : 0 < e
  narrow : e ≤ 1 / 10
  density : Continuous p
  odd : ∀ y, p (-y) = -p y
  support : ∀ y, y ∉ interior (plus e) ∪ interior (minus e) → p y = 0
  smooth : ContDiffOn ℝ 1 Z (shape I (bands e))
  small : ∀ w ∈ shape I (bands e), |Z w| ≤ 1 / 16
  slope : ∀ w ∈ shape I (bands e),
    ‖fderivWithin ℝ Z (shape I (bands e)) w ((0,0),1)‖ ≤ 1 / 16

namespace Admissible

variable (A : Admissible e I p Z)
include A

theorem disjoint : Disjoint (plus e) (minus e) := by
  apply Set.disjoint_left.mpr
  intro y hy hz
  linarith [show 1-e ≤ y from hy.1,show y ≤ -1+e from hz.2,A.narrow]

theorem split : (plus e).indicator p + (minus e).indicator p = p := by
  rw [Pi.add_def, ← indicator_union_of_disjoint A.disjoint]
  ext y
  by_cases h : y ∈ plus e ∪ minus e
  · exact indicator_of_mem h _
  · rw [indicator_of_notMem h]
    exact (A.support y (fun hy ↦ h (hy.elim
      (fun h' ↦ Or.inl (interior_subset h')) (fun h' ↦ Or.inr (interior_subset h'))))).symm

theorem zero : (∫ y, p y) = 0 := by
  have h := integral_neg_eq_self p volume
  simp_rw [A.odd, integral_neg] at h
  linarith

theorem pos_component (hi : UniqueDiffOn ℝ I) :
    Component I Z ((plus e).indicator p) (1-e) (1+e) := by
  refine component_of hi (by linarith [A.positive]) subset_union_left ?_ A.density ?_
    A.smooth A.small A.slope
  · intro y hy
    rw [abs_of_nonneg (by linarith [hy.1,A.narrow])]
    constructor <;> linarith [hy.1,hy.2,A.narrow]
  · intro y hy
    have h : y ∈ plus e := by simpa only [plus,isClosed_Icc.closure_eq] using hy.1
    exact A.support y (fun h' ↦ h'.elim hy.2
      (fun hh ↦ Set.disjoint_left.mp A.disjoint h (interior_subset hh)))

theorem neg_component (hi : UniqueDiffOn ℝ I) :
    Component I Z ((minus e).indicator p) (-1-e) (-1+e) := by
  refine component_of hi (by linarith [A.positive]) subset_union_right ?_ A.density ?_
    A.smooth A.small A.slope
  · intro y hy
    rw [abs_of_nonpos (by linarith [hy.2,A.narrow])]
    constructor <;> linarith [hy.1,hy.2,A.narrow]
  · intro y hy
    have h : y ∈ minus e := by simpa only [minus,isClosed_Icc.closure_eq] using hy.1
    exact A.support y (fun h' ↦ h'.elim
      (fun hh ↦ Set.disjoint_left.mp A.disjoint (interior_subset hh) h) hy.2)

end Admissible

/-- Ordering of the actual upper and lower sheets, including the gap. -/
theorem Admissible.order (A : Admissible e I p Z) (hi : UniqueDiffOn ℝ I)
    {t : ℝ} (ht : t ∈ I) (x : ℝ) :
    StrictMonoOn (fun y ↦ y + Z ((t,x),y)) (bands e) := by
  have one {r : ℝ → ℝ} {a b : ℝ} (C : Component I Z r a b) :
      StrictMonoOn (fun y ↦ y + Z ((t,x),y)) (Icc a b) := by
    let B := physicalBand hi C.width (contDiffOn_const (c := (1:ℝ))) C.smooth
      (by norm_num : (1/16 : ℝ≥0) < 1) C.vertical
    have h := B.strict (show ((t,x),(0 : ℝ)) ∈ cylinder I from ⟨⟨ht,trivial⟩,trivial⟩)
    intro y hy z hz hlt
    have h' := h hlt
    simp only [Sheet.extH, B.clip_eq hy, B.clip_eq hz] at h'
    change y - (0 - Z ((t,1*x),y)) < z - (0 - Z ((t,1*x),z)) at h'
    simpa using h'
  intro y hy z hz hlt
  rcases hy with hy | hy <;> rcases hz with hz | hz
  · exact one (A.pos_component hi) hy hz hlt
  · exfalso
    linarith [A.narrow,show 1-e ≤ y from hy.1,show z ≤ -1+e from hz.2]
  · have hy' := (A.neg_component hi).small ((t,x),y) ⟨⟨ht,trivial⟩,hy⟩
    have hz' := (A.pos_component hi).small ((t,x),z) ⟨⟨ht,trivial⟩,hz⟩
    dsimp only
    linarith [A.narrow,show y ≤ -1+e from hy.2,show 1-e ≤ z from hz.1,
      (abs_le.mp hy').2,(abs_le.mp hz').1]
  · exact one (A.neg_component hi) hy hz hlt

theorem Admissible.support_bands (A : Admissible e I p Z)
    {y : ℝ} (hy : y ∉ bands e) : p y = 0 :=
  A.support y (fun h ↦ hy (h.elim
    (fun hy ↦ Or.inl (interior_subset hy)) (fun hy ↦ Or.inr (interior_subset hy))))

/-- The displayed identity immediately following (nl:profile), now with
the full signed primitive and both bands. -/
theorem W_on_graph (A : Admissible e I p Z) (hi : UniqueDiffOn ℝ I)
    {t y : ℝ} (ht : t ∈ I) (hy : y ∈ bands e) (X : ℝ) :
    W p lam Z ((t,X),y + Z ((t,lam t*X),y)) = tail p y := by
  rw [W_eq_profile,tail, ← integral_indicator measurableSet_Ioi]
  unfold profile
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ bands e
  · have h := (A.order hi ht (lam t*X)).lt_iff_lt hy hz
    simp only [indicator,mem_ofPred_eq,mem_Ioi,h]
  · simp [indicator,A.support_bands hz]


namespace Admissible

variable (A : Admissible e I p Z)
include A

theorem integrable : Integrable p := by
  have h : (Function.support p) ⊆ bands e := fun _ h ↦
    by_contra (fun hy ↦ h (A.support_bands hy))
  exact (integrableOn_iff_integrable_of_support_subset h).mp
    (A.density.continuousOn.integrableOn_compact (isCompact_Icc.union isCompact_Icc))

theorem integrable_levels {t : ℝ} (ht : t ∈ I) (x Y : ℝ) :
    Integrable ({y | Y < y + Z ((t,x),y)}.indicator p) := by
  have hc : ContinuousOn (fun y ↦ y + Z ((t,x),y)) (bands e) :=
    continuousOn_id.add (A.smooth.continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) (fun _ hy ↦ ⟨⟨ht,trivial⟩,hy⟩))
  let S := {y | Y < y + Z ((t,x),y)}
  have hm : MeasurableSet (S ∩ bands e) := by
    obtain ⟨U,hU,he⟩ := continuousOn_iff'.mp hc (Ioi Y) isOpen_Ioi
    change MeasurableSet ((fun y ↦ y + Z ((t,x),y)) ⁻¹' Ioi Y ∩ bands e)
    rw [he]
    exact hU.measurableSet.inter (measurableSet_Icc.union measurableSet_Icc)
  refine (A.integrable.indicator hm).congr (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ bands e
  · simp [S,indicator,hy]
  · simp [indicator,A.support_bands hy]

/-- Central parity is simultaneous in X and Y. The possible equality
in the strict indicator is confined to a null set by strict ordering. -/
theorem W_even (hi : UniqueDiffOn ℝ I) {t : ℝ} (ht : t ∈ I) (X Y : ℝ)
    (hz : ∀ x, ∀ y ∈ bands e, Z ((t,-x),-y) = -Z ((t,x),y)) :
    W p lam Z ((t,-X),-Y) = W p lam Z ((t,X),Y) := by
  let x := lam t * X
  let g := fun y ↦ y + Z ((t,x),y)
  let S := {y ∈ bands e | g y = Y}
  have hs : S.Subsingleton := fun _ hy _ hz' ↦
    (A.order hi ht x).injOn hy.1 hz'.1 (hy.2.trans hz'.2.symm)
  have he : ∀ᵐ y ∂volume, y ∉ S := by
    rw [ae_iff]
    simpa using hs.measure_zero volume
  rw [W_eq_profile,W_eq_profile]
  unfold profile
  rw [← integral_neg_eq_self]
  have h := integral_sub (A.integrable_levels ht x Y) A.integrable
  rw [A.zero,sub_zero] at h
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards [he] with y hy
  by_cases hb : y ∈ bands e
  · have hne : y + Z ((t,x),y) ≠ Y := fun h' ↦ hy ⟨hb,h'⟩
    simp only [indicator,mem_ofPred_eq,mul_neg,hz (lam t * X) y hb,A.odd]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [ite_eq_left (by linarith),ite_eq_right hlt.not_gt,zero_sub]
    · rw [ite_eq_right (by linarith),ite_eq_left hlt,sub_self]
  · simp [indicator,A.odd,A.support_bands hb]

/-- At nonnegative Y the negative sheet contributes nothing. This gives
a pointwise bound by the upper component and locates both plateaux. -/
theorem W_nonneg_half {t : ℝ} (ht : t ∈ I) (X : ℝ) {Y : ℝ} (hY : 0 ≤ Y)
    (hpos : ∀ y ∈ plus e, 0 ≤ p y) (hmass : (∫ y in plus e, p y) = 1) :
    W p lam Z ((t,X),Y) ∈ Icc (0:ℝ) 1 ∧
    (Y ≤ 3/4 → W p lam Z ((t,X),Y) = 1) ∧
    (5/4 ≤ Y → W p lam Z ((t,X),Y) = 0) := by
  let x := lam t * X
  let F := {y | Y < y + Z ((t,x),y)}.indicator p
  have hx : W p lam Z ((t,X),Y) = ∫ y, F y := W_eq_profile _ _ _ _ _ _
  have hoff (y : ℝ) (hy : y ∉ plus e) : F y = 0 := by
    by_cases h : y ∈ minus e
    · refine indicator_of_notMem ?_ _
      change ¬ Y < y + Z ((t,x),y)
      have hb := A.small ((t,x),y) ⟨⟨ht,trivial⟩,Or.inr h⟩
      linarith [A.narrow,show y ≤ -1+e from h.2,(abs_le.mp hb).2]
    · simp [F,indicator,A.support_bands (show y ∉ bands e from fun h' ↦ h'.elim hy h)]
  have hupper (y : ℝ) : 0 ≤ F y ∧ F y ≤ (plus e).indicator p y := by
    by_cases hy : y ∈ plus e
    · rw [indicator_of_mem hy]
      unfold F
      rw [indicator]
      split <;> simp [hpos y hy]
    · rw [indicator_of_notMem hy,hoff y hy]
      exact ⟨le_rfl,le_rfl⟩
  have hnorm : (∫ y, (plus e).indicator p y) = 1 := by
    rw [integral_indicator (show MeasurableSet (plus e) from measurableSet_Icc),hmass]
  rw [hx]
  refine ⟨⟨integral_nonneg (fun y ↦ (hupper y).1),?_⟩,?_,?_⟩
  · exact (integral_mono (A.integrable_levels ht x Y)
      (A.integrable.indicator (show MeasurableSet (plus e) from measurableSet_Icc))
      (fun y ↦ (hupper y).2)).trans_eq hnorm
  · intro hy
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y ↦ ?_)) hnorm
    by_cases hb : y ∈ plus e
    · have hs := A.small ((t,x),y) ⟨⟨ht,trivial⟩,Or.inl hb⟩
      have hlt : Y < y + Z ((t,x),y) := by
        linarith [show 1-e ≤ y from hb.1,A.narrow,(abs_le.mp hs).1]
      simp [F,indicator,hlt,hb]
    · simp [hoff y hb,hb]
  · intro hy
    have hz : F = 0 := by
      ext y
      by_cases hb : y ∈ plus e
      · have hs := A.small ((t,x),y) ⟨⟨ht,trivial⟩,Or.inl hb⟩
        have hlt : ¬Y < y + Z ((t,x),y) := by
          linarith [show y ≤ 1+e from hb.2,A.narrow,(abs_le.mp hs).2]
        simp [F,hlt]
      · exact hoff y hb
    rw [hz]
    exact integral_zero _ _

/-- The lower half uses the zero mass and sign of the lower density.
No central parity of the graph is needed for either plateau. -/
theorem W_bounds {t : ℝ} (ht : t ∈ I) (X Y : ℝ)
    (hpos : ∀ y ∈ plus e, 0 ≤ p y) (hmass : (∫ y in plus e, p y) = 1) :
    W p lam Z ((t,X),Y) ∈ Icc (0:ℝ) 1 ∧
    (|Y| ≤ 3/4 → W p lam Z ((t,X),Y) = 1) ∧
    (5/4 ≤ |Y| → W p lam Z ((t,X),Y) = 0) := by
  rcases le_total 0 Y with h | h
  · rw [abs_of_nonneg h]
    exact A.W_nonneg_half ht X h hpos hmass
  let x := lam t * X
  let F := {y | Y < y + Z ((t,x),y)}.indicator p
  have hx : W p lam Z ((t,X),Y) = ∫ y, F y := W_eq_profile _ _ _ _ _ _
  have hposF (y : ℝ) (hy : y ∈ plus e) : F y = p y := by
    have hb := A.small ((t,x),y) ⟨⟨ht,trivial⟩,Or.inl hy⟩
    exact indicator_of_mem (show Y < y + Z ((t,x),y) by
      linarith [A.narrow,show 1-e ≤ y from hy.1,(abs_le.mp hb).1]) _
  have hneg (y : ℝ) (hy : y ∉ plus e) : p y ≤ 0 := by
    by_cases hy' : y ∈ minus e
    · have hy'' : -y ∈ plus e := ⟨by linarith [show y ≤ -1+e from hy'.2],
                                   by linarith [show -1-e ≤ y from hy'.1]⟩
      linarith [hpos _ hy'',A.odd y]
    · exact (A.support_bands (show y ∉ bands e from fun hh ↦ hh.elim hy hy')).le
  have hbounds (y : ℝ) : p y ≤ F y ∧ F y ≤ (plus e).indicator p y := by
    by_cases hy : y ∈ plus e
    · rw [hposF y hy,indicator_of_mem hy]
      exact ⟨le_rfl,le_rfl⟩
    · rw [indicator_of_notMem hy]
      unfold F
      rw [indicator]
      split <;> simp [hneg y hy]
  have hnorm : (∫ y, (plus e).indicator p y) = 1 := by
    rw [integral_indicator (show MeasurableSet (plus e) from measurableSet_Icc),hmass]
  rw [hx,abs_of_nonpos h]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · exact A.zero.symm.trans_le
      (integral_mono A.integrable (A.integrable_levels ht x Y) (fun y ↦ (hbounds y).1))
  · exact (integral_mono (A.integrable_levels ht x Y)
      (A.integrable.indicator (show MeasurableSet (plus e) from measurableSet_Icc))
      (fun y ↦ (hbounds y).2)).trans_eq hnorm
  · intro hY
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y ↦ ?_)) hnorm
    by_cases hy : y ∈ plus e
    · rw [hposF _ hy,indicator_of_mem hy]
    rw [indicator_of_notMem hy]
    by_cases hy' : y ∈ minus e
    · have hb := A.small ((t,x),y) ⟨⟨ht,trivial⟩,Or.inr hy'⟩
      exact indicator_of_notMem (show ¬Y < y + Z ((t,x),y) by
        linarith [A.narrow,show y ≤ -1+e from hy'.2,(abs_le.mp hb).2]) _
    · simp [F,indicator,A.support_bands (show y ∉ bands e from fun hh ↦ hh.elim hy hy')]
  · intro hY
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y ↦ ?_)) A.zero
    by_cases hy : y ∈ plus e
    · exact hposF _ hy
    by_cases hy' : y ∈ minus e
    · have hb := A.small ((t,x),y) ⟨⟨ht,trivial⟩,Or.inr hy'⟩
      exact indicator_of_mem (show Y < y + Z ((t,x),y) by
        linarith [A.narrow,show -1-e ≤ y from hy'.1,(abs_le.mp hb).1]) _
    · simp [F,indicator,A.support_bands (show y ∉ bands e from fun hh ↦ hh.elim hy hy')]

end Admissible


/-! ## Higher derivatives up to the moving edges

Propagate a jet of
the form `p(η) • M(u,clip η)`. The next jet is the sum of two such terms
weighted by p and its derivative. Both weights vanish at the ends.
-/

theorem support_deriv {S : Set ℝ} (hS : IsClosed S) (hp : ContDiff ℝ ∞ p)
    (hsupp : ∀ y, y ∉ interior S → p y = 0) :
    ∀ y, y ∉ interior S → deriv p y = 0 := by
  have he : EqOn (deriv p) (fun _ ↦ 0) Sᶜ := by
    intro x hx
    have h : p =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [hS.isOpen_compl.mem_nhds hx] with y hy
      exact hsupp y (fun h ↦ hy (interior_subset h))
    exact ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq h).deriv
  have h := he.closure (contDiff_infty_iff_deriv.mp hp).2.continuous continuous_const
  rw [closure_compl] at h
  exact fun _ hy ↦ h hy

namespace Sheet

universe u₁
variable {P V : Type u₁} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {D : Set P} {x : P}
  (B : Sheet D a b) {M : P × ℝ → V}

def atLabel (x : P) : P × ℝ := (x,B.clip (B.invY x))

theorem atLabel_mem (hx : x ∈ D) : B.atLabel x ∈ D ×ˢ Icc a b :=
  ⟨hx,B.clip_mem _⟩

theorem atLabel_cont : ContinuousOn B.atLabel D := by
  have h : ContinuousOn B.invY D := fun _ hx ↦ B.inv_cont hx
  have hc : Continuous B.clip :=
    continuous_subtypeVal.comp (LipschitzWith.projIcc B.le).continuous
  exact continuousOn_id.prodMk (hc.comp_continuousOn h)

def tangentLift (w : P × ℝ) : P →L[ℝ] P × ℝ :=
  inl ℝ P ℝ + (inr ℝ P ℝ).comp (FlowImplicit.linearization (B.A w))

theorem atLabel_deriv (hx : x ∈ D) (hy : B.invY x ∈ interior (Icc a b)) :
    HasFDerivWithinAt B.atLabel (B.tangentLift (B.atLabel x)) D x := by
  have h := (hasFDerivWithinAt_id (𝕜 := ℝ) (s := D) x).prodMk (B.inverse_deriv hx hy)
  have e : B.tangentLift (B.atLabel x) =
      (ContinuousLinearMap.id ℝ P).prod (FlowImplicit.linearization (B.lin x)) := by
    apply ContinuousLinearMap.ext
    intro v
    simp [tangentLift,atLabel,lin]
  rw [e]
  apply h.congr_of_eventuallyEq
  · filter_upwards [(B.inv_cont hx).eventually (mem_interior_iff_mem_nhds.mp hy)] with z hz
    simp only [atLabel,B.clip_eq hz]
    rfl
  · simp [atLabel,B.clip_eq (interior_subset hy)]

def weighted (p : ℝ → ℝ) (M : P × ℝ → V) (u : P) := p (B.invY u) • M (B.atLabel u)

theorem weighted_deriv (hx : x ∈ D) (hp : ContDiff ℝ ∞ p)
    (hsupp : ∀ y, y ∉ interior (Icc a b) → p y = 0)
    (hM : DifferentiableOn ℝ M (D ×ˢ Icc a b)) :
    HasFDerivWithinAt (B.weighted p M)
      (B.weighted p (fun w ↦ (fderivWithin ℝ M (D ×ˢ Icc a b) w).comp (B.tangentLift w)) x +
        B.weighted (_root_.deriv p) (fun w ↦ (FlowImplicit.linearization (B.A w)).smulRight (M w)) x)
      D x := by
  have hm := (hM _ (B.atLabel_mem hx)).hasFDerivWithinAt
  have hd := (hp.differentiable (by simp) (B.invY x)).hasDerivAt
  by_cases hy : B.invY x ∈ interior (Icc a b)
  · have h₁ := hd.comp_hasFDerivWithinAt x (B.inverse_deriv hx hy)
    have h₂ := hm.comp x (B.atLabel_deriv hx hy) (fun _ hu ↦ B.atLabel_mem hu)
    apply (h₁.smul h₂).congr_fderiv
    apply ContinuousLinearMap.ext
    intro v
    simp [weighted,FlowImplicit.linearization,lin,atLabel,smul_smul]
  · have hp₀ := hsupp _ hy
    have hdp := support_deriv isClosed_Icc hp hsupp _ hy
    rw [hdp] at hd
    have hz : HasFDerivAt p (0 : ℝ →L[ℝ] ℝ) (B.invY x) := by simpa using hd.hasFDerivAt
    have hsmall : (fun y ↦ p (B.invY y)) =o[𝓝[D] x] (fun y ↦ y - x) := by
      simpa [Function.comp_def,hp₀] using
        (hz.isLittleO.comp_tendsto (B.inv_cont hx).tendsto).trans_isBigO (B.inverse_order hx)
    have ht := (hM.continuousOn.comp B.atLabel_cont (fun _ hu ↦ B.atLabel_mem hu) x hx).tendsto
    have hprod := hsmall.norm_right.smul_isBigO (ht.isBigO_one ℝ)
    apply HasFDerivWithinAt.of_isLittleO
    apply Asymptotics.IsLittleO.of_norm_right
    simpa [weighted,hp₀,hdp,Function.comp_def] using hprod

theorem smooth_lin {n : ℕ} (hA : ContDiffOn ℝ n B.A (D ×ˢ Icc a b)) :
    ContDiffOn ℝ n (fun w ↦ FlowImplicit.linearization (B.A w)) (D ×ˢ Icc a b) := by
  have hb : ContDiffOn ℝ n (fun w ↦ 1 - (B.A w).comp (inr ℝ P ℝ)) (D ×ˢ Icc a b) :=
    contDiffOn_const.sub (hA.clm_comp contDiffOn_const)
  have hi : ContDiffOn ℝ n (fun w ↦ Ring.inverse (1 - (B.A w).comp (inr ℝ P ℝ)))
      (D ×ˢ Icc a b) := by
    intro w hw
    have hu := IsUnit.one_sub_of_norm_lt_one ((B.bound w hw).trans_lt (by exact_mod_cast B.small))
    obtain ⟨v,hv⟩ := hu
    have hr : ContDiffAt ℝ n Ring.inverse (1 - (B.A w).comp (inr ℝ P ℝ)) := by
      rw [← hv]
      exact contDiffAt_ringInverse ℝ v
    exact hr.comp_contDiffWithinAt w (hb w hw)
  exact hi.clm_comp (hA.clm_comp contDiffOn_const)

/-- Closure of weighted jets under repeated differentiation. This argument
works up to the physical boundary and includes labels at either band edge. -/
theorem weighted_smooth (hs : UniqueDiffOn ℝ D) (hab : a < b) (n : ℕ)
    (hA : ContDiffOn ℝ n B.A (D ×ˢ Icc a b)) (hp : ContDiff ℝ ∞ p)
    (hsupp : ∀ y, y ∉ interior (Icc a b) → p y = 0)
    (hM : ContDiffOn ℝ n M (D ×ˢ Icc a b)) :
    ContDiffOn ℝ n (B.weighted p M) D := by
  induction n generalizing V p with
  | zero =>
    have hi : ContinuousOn B.invY D := fun _ hx ↦ B.inv_cont hx
    exact contDiffOn_zero.mpr ((hp.continuous.comp_continuousOn hi).smul
      (hM.continuousOn.comp B.atLabel_cont (fun _ hx ↦ B.atLabel_mem hx)))
  | succ n ih =>
    rw [Nat.cast_succ] at hA hM ⊢
    rw [contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hs]
    have hAn : ContDiffOn ℝ n B.A (D ×ˢ Icc a b) := hA.of_le (by simp)
    have hMn : ContDiffOn ℝ n M (D ×ˢ Icc a b) := hM.of_le (by simp)
    have hLin := B.smooth_lin hAn
    have hLift : ContDiffOn ℝ n B.tangentLift (D ×ˢ Icc a b) :=
      contDiffOn_const.add (contDiffOn_const.clm_comp hLin)
    have hM₁ := (hM.fderivWithin (hs.prod (uniqueDiffOn_Icc hab)) le_rfl).clm_comp hLift
    have hM₂ := hLin.smulRight hMn
    exact ⟨by simp, _, (ih hAn hp hsupp hM₁).add (ih hAn (contDiff_infty_iff_deriv.mp hp).2
        (support_deriv isClosed_Icc hp hsupp) hM₂),
      fun _ hx ↦ B.weighted_deriv hx hp hsupp (hM.differentiableOn (by simp))⟩

theorem levels_smooth (hs : UniqueDiffOn ℝ D) (hab : a < b) (n : ℕ)
    (hA : ContDiffOn ℝ n B.A (D ×ˢ Icc a b)) (hp : ContDiff ℝ ∞ p)
    (hint : Integrable p) (hsupp : ∀ y, y ∉ interior (Icc a b) → p y = 0) :
    ContDiffOn ℝ (n + 1) (levels B.H p) D := by
  rw [contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hs]
  exact ⟨by simp, B.differential p,
    B.weighted_smooth hs hab n hA hp.neg (by intro y hy; simp [hsupp y hy]) (B.smooth_lin hA),
    fun _ hx ↦ B.levels_deriv hx hint hp.continuous hsupp⟩

end Sheet

theorem W_smooth (hi : UniqueDiffOn ℝ I) (hab : a < b) (n : ℕ)
    (hl : ContDiffOn ℝ (n + 1) lam I) (hZ : ContDiffOn ℝ (n + 1) Z (shape I (Icc a b)))
    {K : ℝ≥0} (hk : K < 1) (hb : VerticalBound I (Icc a b) Z K)
    (hp : ContDiff ℝ ∞ p) (hint : Integrable p)
    (hsupp : ∀ y, y ∉ interior (Icc a b) → p y = 0) :
    ContDiffOn ℝ (n + 1) (W p lam Z) (cylinder I) :=
  (physicalBand hi hab (hl.of_le (by simp)) (hZ.of_le (by simp)) hk hb).levels_smooth
    (unique_cylinder hi) hab n
    ((H_smooth hl hZ).fderivWithin ((unique_cylinder hi).prod (uniqueDiffOn_Icc hab)) le_rfl)
    hp hint hsupp

/-- Splitting a smooth density across separated closed bands preserves all
derivatives. This also handles profiles whose support meets both edges. -/
theorem smooth_part {S T : Set ℝ} (hS : IsClosed S) (hT : IsClosed T)
    (hd : Disjoint S T) (hs : S.indicator p + T.indicator p = p) (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ (S.indicator p) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ S
  · apply (hp.contDiffAt (x := x)).congr_of_eventuallyEq
    have hn : x ∈ Tᶜ := Set.disjoint_left.mp hd hx
    filter_upwards [hT.isOpen_compl.mem_nhds hn] with y hy
    simpa only [Pi.add_apply,indicator_of_notMem (show y ∉ T from hy),add_zero]
      using congrFun hs y
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hS.isOpen_compl.mem_nhds hx] with y hy
    exact indicator_of_notMem hy _

/-- Add the profile integrals inside the cylinder without imposing any
measurability on the graph away from the two bands. -/
theorem Admissible.W_split (A : Admissible e I p Z) (lam : ℝ → ℝ) :
    EqOn (W p lam Z) (W ((plus e).indicator p) lam Z + W ((minus e).indicator p) lam Z)
      (cylinder I) := by
  rintro ⟨⟨t,X⟩,Y⟩ hu
  have h := A.integrable_levels hu.1.1 (lam t * X) Y
  let S := {y | Y < y + Z ((t,lam t * X),y)}
  have h₁ : Integrable (S.indicator ((plus e).indicator p)) := by
    rw [indicator_indicator,inter_comm,← indicator_indicator]
    exact h.indicator (show MeasurableSet (plus e) from measurableSet_Icc)
  have h₂ : Integrable (S.indicator ((minus e).indicator p)) := by
    rw [indicator_indicator,inter_comm,← indicator_indicator]
    exact h.indicator (show MeasurableSet (minus e) from measurableSet_Icc)
  rw [Pi.add_apply,W_eq_profile,W_eq_profile,W_eq_profile]
  unfold profile
  rw [← integral_add' h₁ h₂,← indicator_add',A.split]


/-- Joint regularity up to temporal endpoints from the two component estimates. -/
theorem Admissible.W_C1 (A : Admissible e I p Z) (hi : UniqueDiffOn ℝ I)
    (hl : ContDiffOn ℝ 1 lam I) : ContDiffOn ℝ 1 (W p lam Z) (cylinder I) :=
  (((A.pos_component hi).smooth_W hi hl).add
    ((A.neg_component hi).smooth_W hi hl)).congr (fun _ hu ↦ A.W_split lam hu)

/-- Regularity through all moving edges, to any common finite order. -/
theorem Admissible.W_smooth (A : Admissible e I p Z) (hi : UniqueDiffOn ℝ I)
    (n : ℕ) (hl : ContDiffOn ℝ (n + 1) lam I) (hp : ContDiff ℝ ∞ p)
    (hz : ContDiffOn ℝ (n + 1) Z (shape I (bands e))) :
    ContDiffOn ℝ (n + 1) (W p lam Z) (cylinder I) := by
  have h₁ := A.pos_component hi
  have h₂ := A.neg_component hi
  have hp₁ := smooth_part (S := plus e) isClosed_Icc isClosed_Icc A.disjoint A.split hp
  have hp₂ := smooth_part (S := minus e) isClosed_Icc isClosed_Icc A.disjoint.symm
    ((add_comm _ _).trans A.split) hp
  have hK : (1 / 16 : ℝ≥0) < 1 := by norm_num
  have hw₁ := GsqgSingular.GraphLevel.W_smooth hi h₁.width n hl
    (hz.mono (fun _ h ↦ ⟨h.1,Or.inl h.2⟩)) hK h₁.vertical hp₁ h₁.int h₁.supp
  have hw₂ := GsqgSingular.GraphLevel.W_smooth hi h₂.width n hl
    (hz.mono (fun _ h ↦ ⟨h.1,Or.inr h.2⟩)) hK h₂.vertical hp₂ h₂.int h₂.supp
  exact (hw₁.add hw₂).congr (fun _ hu ↦ A.W_split lam hu)

theorem unique_bands (he : 0 < e) : UniqueDiffOn ℝ (bands e) := by
  intro y hy
  rcases hy with hy | hy
  · exact (uniqueDiffOn_Icc (show 1-e < 1+e by linarith) _ hy).mono subset_union_left
  · exact (uniqueDiffOn_Icc (show -1-e < -1+e by linarith) _ hy).mono subset_union_right

/-- Fixed-time version of the regularity assertion before nl:level. Only
spatial derivatives of the given graph occur, and the scale is a number. -/
theorem spatial_smooth {z : Point → ℝ} (l : ℝ) (n : ℕ) (he : 0 < e) (he' : e ≤ 1/10)
    (hp : ContDiff ℝ ∞ p) (ho : ∀ y, p (-y) = -p y)
    (hs : ∀ y, y ∉ interior (plus e) ∪ interior (minus e) → p y = 0)
    (hz : ContDiffOn ℝ (n + 1) z (univ ×ˢ bands e))
    (hsmall : ∀ w ∈ univ ×ˢ bands e, |z w| ≤ 1/16)
    (hslope : ∀ w ∈ univ ×ˢ bands e,
      ‖fderivWithin ℝ z (univ ×ˢ bands e) w (0,1)‖ ≤ 1/16) :
    ContDiff ℝ (n + 1) (fun u : Point ↦
      profile p (fun y ↦ y + z (l*u.1,y)) u.2) := by
  let q : Event → Point := fun u ↦ (u.1.2,u.2)
  let Z := z ∘ q
  have hm : MapsTo q (shape univ (bands e)) (univ ×ˢ bands e) :=
    fun _ h ↦ ⟨trivial,h.2⟩
  have hZ : ContDiffOn ℝ (n + 1) Z (shape univ (bands e)) :=
    hz.comp (contDiffOn_fst.snd.prodMk contDiffOn_snd) hm
  have ha : Admissible e univ p Z := by
    refine ⟨he,he',hp.continuous,ho,hs,hZ.of_le (by simp),
      fun _ h ↦ hsmall _ (hm h),?_⟩
    intro w hw
    have d := hasFDerivWithinAt_id (𝕜 := ℝ) (s := shape univ (bands e)) w
    have hd := (hz.differentiableOn (by simp) _ (hm hw)).hasFDerivWithinAt.comp w
      (d.fst.snd.prodMk d.snd) hm
    unfold Z
    rw [hd.fderivWithin (unique_shape uniqueDiffOn_univ (unique_bands he) w hw)]
    exact hslope _ (hm hw)
  have hw := ha.W_smooth uniqueDiffOn_univ n
    (contDiffOn_const (c := l)) hp hZ
  have hc : ContDiffOn ℝ (n + 1) (fun u : Point ↦ (((0:ℝ),u.1),u.2)) univ :=
    (contDiffOn_const.prodMk contDiffOn_fst).prodMk contDiffOn_snd
  apply contDiffOn_univ.mp
  refine (hw.comp hc (fun _ _ ↦ ⟨⟨trivial,trivial⟩,trivial⟩)).congr ?_
  intro u _
  exact (W_eq_profile p (fun _ ↦ l) Z 0 u.1 u.2).symm

theorem Admissible.outside (A : Admissible e I p Z) (hi : UniqueDiffOn ℝ I)
    (hl : ContDiffOn ℝ 1 lam I) {t X Y : ℝ} (ht : t ∈ I)
    (h : ¬(3 / 4 < |Y| ∧ |Y| < 5 / 4)) :
    fderivWithin ℝ (W p lam Z) (cylinder I) ((t,X),Y) = 0 := by
  have hu : ((t,X),Y) ∈ cylinder I := ⟨⟨ht,trivial⟩,trivial⟩
  have h₁ := A.pos_component hi
  have h₂ := A.neg_component hi
  have hd := ((h₁.smooth_W hi hl).differentiableOn one_ne_zero _ hu).hasFDerivWithinAt.add
    ((h₂.smooth_W hi hl).differentiableOn one_ne_zero _ hu).hasFDerivWithinAt
  rw [(hd.congr' (A.W_split lam) hu).fderivWithin (unique_cylinder hi _ hu),
    h₁.outside hi hl ht h,h₂.outside hi hl ht h,add_zero]

namespace Sheet

variable (B : Sheet s a b)

/-- Parameters in the actual closed image of one band. -/
def sheet : Set X := {v | v ∈ s ∧ B.invY v ∈ Icc a b}

theorem in_sheet (hu : u ∈ s) :
    u ∈ B.sheet ↔ ∃ y ∈ Icc a b, B.H (u,y) = y := by
  constructor
  · intro h
    exact ⟨B.invY u,h.2,(B.inverse_iff hu h.2).mpr rfl⟩
  · rintro ⟨y,hy,he⟩
    exact ⟨hu,(B.inverse_iff hu hy).mp he ▸ hy⟩

theorem residual (hu : u ∈ s) (v : X) (r : ℝ) :
    Ring.inverse (1 - (B.lin u).comp (inr ℝ X ℝ)) (r - B.lin u (v,r)) =
    r - FlowImplicit.linearization (B.lin u) v := by
  let L := B.lin u
  let D := 1 - L.comp (inr ℝ X ℝ)
  have he : r - L (v,r) = D r - L (v,0) := by
    change r - L (v,r) = r - L (0,r) - L (v,0)
    rw [sub_sub,← map_add]
    simp
  have hc : Ring.inverse D (D r) = r :=
    congrArg (fun M : ℝ →L[ℝ] ℝ ↦ M r) (Ring.inverse_mul_cancel _ (B.unit_lin hu))
  change Ring.inverse D (r - L (v,r)) = _
  rw [he,map_sub,hc]
  rfl

/-- On the image of the closed band the inverse has the implicit
derivative even at a boundary point. Evaluate the Taylor remainder on
the actual inverse to stay within the domain of H. -/
theorem sheet_deriv (hu : u ∈ B.sheet) :
    HasFDerivWithinAt B.invY (FlowImplicit.linearization (B.lin u)) B.sheet u := by
  let R (v : X) := (v,B.invY v)
  have hs : B.sheet ⊆ s := fun _ h ↦ h.1
  have hR : ContinuousWithinAt R B.sheet u :=
    continuousWithinAt_id.prodMk ((B.inv_cont hu.1).mono hs)
  have hT : Tendsto R (𝓝[B.sheet] u) (𝓝[s ×ˢ Icc a b] (R u)) :=
    hR.tendsto_nhdsWithin (fun _ h ↦ ⟨h.1,h.2⟩)
  have hO : (fun v ↦ R v - R u) =O[𝓝[B.sheet] u] (fun v ↦ v-u) :=
    (Asymptotics.isBigO_refl _ _).prod_left ((B.inverse_order hu.1).mono
      (nhdsWithin_mono _ hs))
  have hd : HasFDerivWithinAt B.H (B.lin u) (s ×ˢ Icc a b) (R u) := by
    rw [lin,B.clip_eq hu.2]
    exact B.deriv _ ⟨hu.1,hu.2⟩
  have ht := (hd.isLittleO.comp_tendsto hT).trans_isBigO hO
  let D := Ring.inverse (1 - (B.lin u).comp (inr ℝ X ℝ))
  have he (v : X) (hv : v ∈ B.sheet) : B.H (R v) = B.invY v :=
    (B.inverse_iff hv.1 hv.2).mpr rfl
  apply HasFDerivWithinAt.of_isLittleO
  refine ((D.isBigO_comp _ _).trans_isLittleO ht).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_mem_nhdsWithin] with v hv
  simp only [Function.comp_apply,he _ hv,he _ hu]
  exact B.residual hu.1 (v-u) (B.invY v - B.invY u)

theorem sheet_smooth (n : ℕ) (hA : ContDiffOn ℝ n B.A (s ×ˢ Icc a b)) :
    ContDiffOn ℝ (n + 1) B.invY B.sheet := by
  have hs : B.sheet ⊆ s := fun _ h ↦ h.1
  have hi : ContinuousOn B.invY s := fun _ hu ↦ B.inv_cont hu
  have h (k : ℕ) (hk : ContDiffOn ℝ k B.A (s ×ˢ Icc a b))
      (hy : ContDiffOn ℝ k B.invY B.sheet) :
      ContDiffOn ℝ (k + 1) B.invY B.sheet := by
    have hL : ContDiffOn ℝ k B.lin B.sheet := by
      refine (hk.comp (contDiffOn_id.prodMk hy)
        (fun _ hv ↦ ⟨hv.1,hv.2⟩)).congr ?_
      intro v hv
      simp [lin,B.clip_eq hv.2]
    have hD := FlowImplicit.smooth_linearization hL (fun _ hv ↦ B.unit_lin hv.1)
    intro v hv
    rw [contDiffWithinAt_succ_iff_hasFDerivWithinAt (by simp),insert_eq_of_mem hv]
    exact ⟨B.sheet,self_mem_nhdsWithin,by simp,_,fun _ hw ↦ B.sheet_deriv hw,hD _ hv⟩
  induction n with
  | zero => exact h 0 hA (contDiffOn_zero.mpr (hi.mono hs))
  | succ n ih =>
    apply h _ hA
    rw [Nat.cast_succ] at hA ⊢
    exact ih (hA.of_le (by simp))

end Sheet
end GsqgSingular.GraphLevel
