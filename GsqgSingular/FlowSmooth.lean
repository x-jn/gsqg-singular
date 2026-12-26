/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/FlowSmooth.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0. -/
module

public import GsqgSingular.FlowBasic
public import GsqgSingular.FlowIntegral
public import GsqgSingular.FlowImplicit
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Calculus.TangentCone.Prod

@[expose] public section

/-!
# Joint regularity of the two-time characteristic flow

For the frozen velocity in Lemma 6.3, rescale a short part of each
trajectory to the same unit interval. The integral equation is then
a smooth contraction on a Banach space of curves. Subdivision handles
arbitrary time lengths and either time orientation. The scalar time
parameter can vary at either end of a trajectory.
-/

noncomputable section
namespace GsqgSingular.FlowSmooth

open Set Filter Metric Topology TorusFlow
open scoped ContDiff NNReal

abbrev UnitSeg := Icc (0 : ℝ) 1
abbrev Arc (F : Type) [TopologicalSpace F] := C(UnitSeg, F)

section Superposition

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pointwise evaluation as a bounded bilinear map on continuous curves. -/
def applyAlong : Arc (E →L[ℝ] F) →L[ℝ] Arc E →L[ℝ] Arc F := by
  let act (A : Arc (E →L[ℝ] F)) (p : Arc E) : Arc F :=
    ⟨fun t => A t (p t), A.continuous.clm_apply p.continuous⟩
  let B := LinearMap.mk₂ ℝ act
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun A p q => ContinuousMap.ext fun t => (A t).map_add (p t) (q t))
    (fun c A p => ContinuousMap.ext fun t => (A t).map_smul c (p t))
  refine LinearMap.mkContinuous₂ (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ)
    (E := Arc (E →L[ℝ] F)) (F := Arc E) (G := Arc F) B 1 (fun A p => ?_)
  rw [one_mul]
  refine (ContinuousMap.norm_le (act A p) (mul_nonneg (norm_nonneg A) (norm_nonneg p))).2 fun t => ?_
  exact ((A t).le_opNorm (p t)).trans
    (mul_le_mul (A.norm_coe_le_norm t) (p.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _))

def curves (s : Set E) : Set (Arc E) := {p | ∀ t, p t ∈ s}

variable {s : Set E} {f : E → F}

/-- Superposition on curves valued in the closed set. Values elsewhere are
irrelevant to all within-derivative statements. -/
def lift (hf : ContinuousOn f s) (p : Arc E) : Arc F := by
  classical
  exact if hp : p ∈ curves s then
    ⟨fun t => f (p t), hf.comp_continuous p.continuous hp⟩ else 0

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem lift_apply (hf : ContinuousOn f s) {p : Arc E} (hp : p ∈ curves s) (t : UnitSeg) :
    lift hf p t = f (p t) := by
  simp [lift, hp]

variable [ProperSpace E]

/-- Uniform differentiability along one compact curve follows from uniform
continuity of the derivative on its bounded enlargement in the closed slab. -/
theorem lift_deriv (hs : IsClosed s) (hc : Convex ℝ s)
    (hu : UniqueDiffOn ℝ s) (hf : ContDiffOn ℝ ∞ f s)
    {p : Arc E} (hp : p ∈ curves s) :
    HasFDerivWithinAt (lift hf.continuousOn)
      (applyAlong (lift (hf.continuousOn_fderivWithin hu (by simp)) p)) (curves s) p := by
  let D := fderivWithin ℝ f s
  have hd : ContinuousOn D s := hf.continuousOn_fderivWithin hu (by simp)
  let K := closedBall (0 : E) (‖p‖ + 1) ∩ s
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right hs
  have huc := hK.uniformContinuousOn_of_continuous (hd.mono inter_subset_right)
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  have hmin : 0 < min δ 1 := lt_min hδ one_pos
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p hmin)]
    with q hq hsmall
  refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).2 fun t => ?_
  change ‖lift hf.continuousOn q t - lift hf.continuousOn p t -
    lift hd p t (q t - p t)‖ ≤ ε * ‖q-p‖
  rw [lift_apply _ hq, lift_apply _ hp, lift_apply _ hp]
  let U := s ∩ ball (p t) (min δ 1)
  have hpU : p t ∈ U := ⟨hp t, mem_ball_self hmin⟩
  have hqU : q t ∈ U := ⟨hq t, lt_of_le_of_lt
    (ContinuousMap.dist_apply_le_dist t) hsmall⟩
  have huK : U ⊆ K := by
    intro y hy
    have hdist : dist y (p t) < 1 := lt_of_lt_of_le hy.2 (min_le_right _ _)
    refine ⟨?_, hy.1⟩
    rw [mem_closedBall, dist_zero_right]
    exact (norm_le_norm_add_const_of_dist_le hdist.le).trans
      (add_le_add (p.norm_coe_le_norm t) le_rfl)
  have hb (z : E) (hz : z ∈ U) : ‖D z - D (p t)‖ ≤ ε := by
    rw [← dist_eq_norm]
    exact (hclose z (huK hz) _ (huK hpU)
      (lt_of_lt_of_le hz.2 (min_le_left _ _))).le
  have hdf (z : E) (hz : z ∈ U) : HasFDerivWithinAt f (D z) U z :=
    ((hf.differentiableOn (by simp)) z hz.1).hasFDerivWithinAt.mono inter_subset_left
  exact ((hc.inter (convex_ball _ _)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    hdf hb hpU hqU).trans (mul_le_mul_of_nonneg_left ((q-p).norm_coe_le_norm t) hε.le)

/-- Smooth superposition, without assuming an extension past the endpoints. -/
theorem lift_smooth (hs : IsClosed s) (hc : Convex ℝ s)
    (hu : UniqueDiffOn ℝ s) (hf : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (lift hf.continuousOn) (curves s) := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun _ hp => (lift_deriv hs hc hu hf hp).continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
    intro p hp
    have hd : ContDiffOn ℝ ∞ (fderivWithin ℝ f s) s := hf.fderivWithin hu (by simp)
    let A : Arc (E →L[ℝ] F) →L[ℝ] (Arc E →L[ℝ] Arc F) := applyAlong
    refine ⟨curves s, ?_, by simp, (fun q => A (lift hd.continuousOn q)),
      fun _ hq => lift_deriv hs hc hu hf hq, ?_⟩
    · rw [insert_eq_of_mem hp]
      exact self_mem_nhdsWithin
    · have hA : ContDiff ℝ n A :=
        @ContinuousLinearMap.contDiff ℝ (Arc (E →L[ℝ] F)) (Arc E →L[ℝ] Arc F) _ _ _ _ _ n A
      exact hA.comp_contDiffOn (ih hd)

end Superposition

section Segment

open FlowIntegral

abbrev SpaceTime := ℝ × Point
abbrev Slab (S : ℝ) : Set SpaceTime := Icc 0 S ×ˢ (univ : Set Point)

def constCurve : Point →L[ℝ] Arc Point where
  toFun x := ContinuousMap.const _ x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := ContinuousMap.continuous_of_continuous_uncurry _ continuous_fst

def pairCurve : Arc ℝ × Arc Point →L[ℝ] Arc SpaceTime where
  toFun x := x.1.prodMk x.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := ContinuousMap.continuous_of_continuous_uncurry _
    ((continuous_fst.fst.eval continuous_snd).prodMk (continuous_fst.snd.eval continuous_snd))

def unitTime : Arc ℝ := ⟨Subtype.val, continuous_subtypeVal⟩

def timeCurve (a b : ℝ) : Arc ℝ :=
  a • ContinuousMap.const _ (1 : ℝ) + (b-a) • unitTime

theorem timeCurve_apply (a b : ℝ) (r : UnitSeg) :
    timeCurve a b r = a + (b-a) * r.val := by
  change a * 1 + (b-a) * r.val = _
  rw [mul_one]

variable {S : ℝ} {u : Velocity}

theorem rescale_mem {x y : ℝ} (hx : x ∈ Icc 0 S) (hy : y ∈ Icc 0 S) :
    MapsTo (fun r : ℝ => x + (y-x) * r) UnitSeg (Icc 0 S) := by
  intro r hr
  have hh := (convex_Icc (𝕜 := ℝ) 0 S).lineMap_mem hx hy hr
  rw [AffineMap.lineMap_apply] at hh
  change x + (y - x) * r ∈ Icc 0 S
  convert hh using 1
  change x + (y-x) * r = r * (y-x) + x
  ring

theorem pair_mem {x y : ℝ} (hx : x ∈ Icc 0 S) (hy : y ∈ Icc 0 S) (q : Arc Point) :
    pairCurve (timeCurve x y, q) ∈ curves (Slab S) := by
  intro r
  refine ⟨?_, trivial⟩
  change timeCurve x y r ∈ Icc 0 S
  rw [timeCurve_apply]
  exact rescale_mem hx hy r.property

variable (hu : ContDiffOn ℝ ∞ u.uncurry (Slab S))

def rhs (x y : ℝ) (q : Arc Point) : Arc Point :=
  (y-x) • lift hu.continuousOn (pairCurve (timeCurve x y, q))

theorem rhs_apply {x y : ℝ} (hx : x ∈ Icc 0 S) (hy : y ∈ Icc 0 S) (q : Arc Point)
    (r : UnitSeg) :
    rhs hu x y q r = (y-x) • u (x + (y-x) * r.val) (q r) := by
  rw [rhs, smul_apply, lift_apply _ (pair_mem hx hy q)]
  change (y-x) • u (timeCurve x y r) (q r) = _
  rw [timeCurve_apply]

/-- Picard map in the rescaled time. The initial coordinate and both
endpoints are allowed to vary with the parameter. -/
def step (a b : SpaceTime → ℝ) (z : SpaceTime → Point)
    (p : SpaceTime × Arc Point) : Arc Point :=
  constCurve (z p.1) + J (rhs hu (a p.1) (b p.1) p.2)

variable {a b : SpaceTime → ℝ} {z : SpaceTime → Point}

theorem step_smooth (hS : 0 < S)
    (ha : ContDiffOn ℝ ∞ a (Slab S)) (hb : ContDiffOn ℝ ∞ b (Slab S))
    (hai : MapsTo a (Slab S) (Icc 0 S)) (hbi : MapsTo b (Slab S) (Icc 0 S))
    (hz : ContDiffOn ℝ ∞ z (Slab S)) :
    ContDiffOn ℝ ∞ (step hu a b z) (Slab S ×ˢ (univ : Set (Arc Point))) := by
  let D := Slab S ×ˢ (univ : Set (Arc Point))
  have ha' : ContDiffOn ℝ ∞ (fun p : SpaceTime × Arc Point => a p.1) D :=
    ha.comp contDiffOn_fst (fun _ hp => hp.1)
  have hb' : ContDiffOn ℝ ∞ (fun p : SpaceTime × Arc Point => b p.1) D :=
    hb.comp contDiffOn_fst (fun _ hp => hp.1)
  have hz' : ContDiffOn ℝ ∞ (fun p : SpaceTime × Arc Point => z p.1) D :=
    hz.comp contDiffOn_fst (fun _ hp => hp.1)
  have ht : ContDiffOn ℝ ∞
      (fun p : SpaceTime × Arc Point => timeCurve (a p.1) (b p.1)) D :=
    (ha'.smul contDiffOn_const).add ((hb'.sub ha').smul contDiffOn_const)
  have hh := lift_smooth (isClosed_Icc.prod isClosed_univ)
    ((convex_Icc _ _).prod convex_univ) ((uniqueDiffOn_Icc hS).prod uniqueDiffOn_univ) hu
  have hq := pairCurve.contDiff.comp_contDiffOn (ht.prodMk contDiffOn_snd)
  have hl := hh.comp hq (fun p hp => pair_mem (hai hp.1) (hbi hp.1) p.2)
  exact (constCurve.contDiff.comp_contDiffOn hz').add
    (J.contDiff.comp_contDiffOn ((hb'.sub ha').smul hl))

/-- The contraction constant is independent of the choice of initial point. -/
theorem step_lipschitz {K : ℝ≥0} (hK : ∀ t ∈ Icc 0 S, LipschitzWith K (u t))
    {p : SpaceTime} (hai : a p ∈ Icc 0 S) (hbi : b p ∈ Icc 0 S)
    (hsmall : 2 * (K : ℝ) * |b p - a p| ≤ 1) :
    LipschitzWith (1/2) (fun q => step hu a b z (p,q)) := by
  apply LipschitzWith.of_dist_le_mul
  intro q q'
  simp only [step, dist_eq_norm, add_sub_add_left_eq_sub]
  rw [← map_sub]
  refine (J.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) norm_J).trans ?_)
  refine (ContinuousMap.norm_le _ (mul_nonneg (NNReal.coe_nonneg (1/2)) (norm_nonneg (q-q')))).2 ?_
  intro t
  rw [sub_apply, rhs_apply hu hai hbi, rhs_apply hu hai hbi,
    ← smul_sub, norm_smul, Real.norm_eq_abs]
  have h₁ := (hK _ (rescale_mem hai hbi t.property)).dist_le_mul (q t) (q' t)
  rw [dist_eq_norm, dist_eq_norm] at h₁
  refine (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul ?_ ((q - q').norm_coe_le_norm t) (norm_nonneg _) (NNReal.coe_nonneg _)
  norm_num
  linarith

theorem rescaled_fixed {p : SpaceTime} {X : ℝ → Point} (hX : Trajectory S u X)
    (hai : a p ∈ Icc 0 S) (hbi : b p ∈ Icc 0 S) {q : Arc Point}
    (hz : z p = X (a p)) (hq : ∀ r, q r = X (a p + (b p - a p) * r.val)) :
    step hu a b z (p,q) = q := by
  let τ := fun r : ℝ => a p + (b p - a p) * r
  have hτ : MapsTo τ UnitSeg (Icc 0 S) := rescale_mem hai hbi
  have hd (r : ℝ) (hr : r ∈ UnitSeg) :
      HasDerivWithinAt (X ∘ τ) (rhs hu (a p) (b p) q ⟨r,hr⟩) UnitSeg r := by
    rw [rhs_apply hu hai hbi, hq]
    have hv : HasDerivWithinAt τ (b p - a p) UnitSeg r := by
      simpa only [mul_one] using!
        ((hasDerivWithinAt_id r UnitSeg).const_mul (b p - a p)).const_add (a p)
    exact (hX _ (hτ hr)).scomp r hv hτ
  apply ContinuousMap.ext
  intro r
  change z p + J (rhs hu (a p) (b p) q) r = q r
  rw [J_trajectory _ (X ∘ τ) hd, hq, hz]
  simp only [Function.comp_apply, τ, mul_zero, add_zero, add_sub_cancel]

include hu in
theorem joint_short {K : ℝ≥0} (hS : 0 < S)
    (hK : ∀ t ∈ Icc 0 S, LipschitzWith K (u t))
    {X : SpaceTime → ℝ → Point} (hX : ∀ p ∈ Slab S, Trajectory S u (X p))
    (ha : ContDiffOn ℝ ∞ a (Slab S)) (hb : ContDiffOn ℝ ∞ b (Slab S))
    (hai : MapsTo a (Slab S) (Icc 0 S)) (hbi : MapsTo b (Slab S) (Icc 0 S))
    (hinit : ContDiffOn ℝ ∞ (fun p => X p (a p)) (Slab S))
    (hsmall : ∀ p ∈ Slab S, 2 * (K : ℝ) * |b p - a p| ≤ 1) :
    ContDiffOn ℝ ∞ (fun p => X p (b p)) (Slab S) := by
  classical
  have hseg (p : SpaceTime) : ∃ q : Arc Point, p ∈ Slab S → ∀ r, q r =
      X p (a p + (b p - a p) * r.val) := by
    by_cases hp : p ∈ Slab S
    · have ht := HasDerivWithinAt.continuousOn (hX p hp)
      refine ⟨⟨_, ht.comp_continuous
        (f := fun r : UnitSeg => a p + (b p - a p) * r.val)
        (continuous_const.add (continuous_const.mul continuous_subtypeVal))
        (fun r => rescale_mem (hai hp) (hbi hp) r.property)⟩, fun _ _ => rfl⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose g hg using hseg
  have hc : ContDiffOn ℝ ∞ g (Slab S) :=
    FlowImplicit.smooth ((uniqueDiffOn_Icc hS).prod uniqueDiffOn_univ)
      (step_smooth hu hS ha hb hai hbi hinit) (by norm_num : (1/2 : ℝ≥0) < 1)
      (fun _ hp => step_lipschitz hu hK (hai hp) (hbi hp) (hsmall _ hp))
      (fun p hp => rescaled_fixed hu (hX p hp) (hai hp) (hbi hp) rfl (hg p hp))
  let e : UnitSeg := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  let ev : Arc Point →L[ℝ] Point := ContinuousMap.evalCLM ℝ e
  refine (ev.contDiff.comp_contDiffOn hc).congr ?_
  intro p hp
  change X p (b p) = g p e
  rw [hg p hp]
  simp [e]

include hu in
/-- Halving the moving segment preserves smoothness of the midpoint and the
time-domain condition. Neither endpoint needs to be fixed or interior. -/
theorem joint_dyadic {K : ℝ≥0} (hS : 0 < S)
    (hK : ∀ t ∈ Icc 0 S, LipschitzWith K (u t))
    {X : SpaceTime → ℝ → Point} (hX : ∀ p ∈ Slab S, Trajectory S u (X p))
    (ha : ContDiffOn ℝ ∞ a (Slab S)) (hb : ContDiffOn ℝ ∞ b (Slab S))
    (hai : MapsTo a (Slab S) (Icc 0 S)) (hbi : MapsTo b (Slab S) (Icc 0 S))
    (hinit : ContDiffOn ℝ ∞ (fun p => X p (a p)) (Slab S))
    (n : ℕ) (hbound : ∀ p ∈ Slab S, 2 * (K : ℝ) * |b p - a p| ≤ 2^n) :
    ContDiffOn ℝ ∞ (fun p => X p (b p)) (Slab S) := by
  induction n generalizing a b with
  | zero =>
    exact joint_short hu hS hK hX ha hb hai hbi hinit (by simpa using hbound)
  | succ n ih =>
    let m := fun p => (a p + b p) * (1/2 : ℝ)
    have hm : ContDiffOn ℝ ∞ m (Slab S) := (ha.add hb).mul contDiffOn_const
    have hmi : MapsTo m (Slab S) (Icc 0 S) := by
      intro p hp
      obtain ⟨ha₁, ha₂⟩ := hai hp
      obtain ⟨hb₁, hb₂⟩ := hbi hp
      unfold m
      exact ⟨by linarith, by linarith⟩
    have hhalf (p : SpaceTime) (hp : p ∈ Slab S) :
        2 * (K : ℝ) * |(b p - a p) / 2| ≤ 2 ^ n := by
      have h := hbound p hp
      rw [pow_succ] at h
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hmid : ContDiffOn ℝ ∞ (fun p => X p (m p)) (Slab S) := by
      refine ih ha hm hai hmi hinit (fun p hp => ?_)
      rw [show m p - a p = (b p - a p) / 2 by unfold m; ring]
      exact hhalf _ hp
    refine ih hm hb hmi hbi hmid (fun p hp => ?_)
    rw [show b p - m p = (b p - a p) / 2 by unfold m; ring]
    exact hhalf _ hp

end Segment

variable {S : ℝ} {u : Velocity}

/-- Joint smoothness of a family of trajectories between any two smoothly
varying times. Only the value at the starting time must depend smoothly on
the parameter. No continuity hypothesis on the chosen trajectories is needed. -/
theorem flow_joint (hS : 0 < S) (hu : ContDiffOn ℝ ∞ u.uncurry (Slab S))
    (hp : ∀ t ∈ Icc 0 S, Periodic (u t))
    {X : SpaceTime → ℝ → Point} (hX : ∀ p ∈ Slab S, Trajectory S u (X p))
    {a b : SpaceTime → ℝ} (ha : ContDiffOn ℝ ∞ a (Slab S))
    (hb : ContDiffOn ℝ ∞ b (Slab S)) (hai : MapsTo a (Slab S) (Icc 0 S))
    (hbi : MapsTo b (Slab S) (Icc 0 S))
    (hinit : ContDiffOn ℝ ∞ (fun p => X p (a p)) (Slab S)) :
    ContDiffOn ℝ ∞ (fun p => X p (b p)) (Slab S) := by
  obtain ⟨K, hK⟩ := uniform_lipschitz (of_smooth hS hu hp)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * (K : ℝ) * S) (show (1:ℝ) < 2 by norm_num)
  refine joint_dyadic hu hS hK hX ha hb hai hbi hinit n fun p hmem => ?_
  obtain ⟨ha₁, ha₂⟩ := hai hmem
  obtain ⟨hb₁, hb₂⟩ := hbi hmem
  exact (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩)
    (by positivity : 0 ≤ 2 * (K : ℝ))).trans hn.le

/-- A fixed reference time and a variable final time. -/
theorem trace_smooth (h : TorusFlow.Regular S u) (hu : ContDiffOn ℝ ∞ u.uncurry (Slab S))
    (a : Icc 0 S) :
    ContDiffOn ℝ ∞ (fun p : SpaceTime => tracePath h a p.2 p.1) (Slab S) :=
  flow_joint (X := fun p => tracePath h a p.2) (a := fun _ => a.val) (b := Prod.fst)
    h.positive hu h.periodic
    (fun _ _ => trace_solves h a _) contDiffOn_const contDiffOn_fst
    (fun _ _ => a.property) (fun _ hp => hp.1)
    (contDiffOn_snd.congr fun _ _ => trace_start h a _)

/-- Both the flow and its inverse between two fixed times are smooth maps. -/
theorem flow_smooth (h : TorusFlow.Regular S u) (hu : ContDiffOn ℝ ∞ u.uncurry (Slab S))
    (a b : Icc 0 S) : ContDiff ℝ ∞ (flow h a b) :=
  (trace_smooth h hu a).comp_contDiff (f := fun x : Point => (b.val,x))
    (contDiff_const.prodMk contDiff_id) (fun _ => ⟨b.property,trivial⟩)

end GsqgSingular.FlowSmooth
