/- Jianuo Xu, 2026. CC BY 4.0.
   Finite-order extension of this project's FlowFamily.lean.
   The rescaled trajectory calculation follows Xu, Gsqg/FlowSmooth.lean,
   x-jn/gsqg-blowup at 5315524442723829cee65b04dccfa85617ac1f0a. -/
module

public import GsqgSingular.EarlyProfileParametric
public import GsqgSingular.PropagatorIVP

@[expose] public section

/-!
# The two-time flow for a nonperiodic Lipschitz velocity

The affine part of the early drift may grow linearly on the entire plane.
No uniform bound on the velocity, time derivative or periodic extension
enters its existence or finite spatial regularity.
-/

noncomputable section
open Set Filter
open scoped ContDiff NNReal Topology

namespace GsqgSingular.EarlyProfile
open FlowSmooth FlowIntegral
open TorusFlow (Trajectory)

variable {P : Type*} [TopologicalSpace P] {S : ℝ} {U : P → Velocity} {j : ℕ}

abbrev Families (j : ℕ) (S : ℝ) (U : P → Velocity) : Prop :=
  CJets j (fun z : P × Icc 0 S => U z.1 z.2)

section Segment
variable {a b : P → ℝ} {K : ℝ≥0} {X : P → Point → ℝ → Point}

/-- A short time step with continuously varying endpoints and velocities. -/
theorem family_short (hU : Families j S U)
    (hK : ∀ p, ∀ t ∈ Icc 0 S, LipschitzWith K (U p t))
    (hX : ∀ p x, Trajectory S (U p) (X p x)) (ha : Continuous a) (hb : Continuous b)
    (hai : ∀ p, a p ∈ Icc 0 S) (hbi : ∀ p, b p ∈ Icc 0 S)
    (hinit : CJets j (fun p x => X p x (a p)))
    (hsmall : ∀ p, 2 * (K : ℝ) * |b p - a p| ≤ 1) :
    CJets j (fun p x => X p x (b p)) := by
  let τ (p : P) (r : ℝ) := a p + (b p - a p) * r
  have hτ (p : P) : MapsTo (τ p) UnitSeg (Icc 0 S) := rescale_mem (hai p) (hbi p)
  let T (z : P × UnitSeg) : P × Icc 0 S := (z.1, ⟨τ z.1 z.2,hτ z.1 z.2.property⟩)
  have hT : Continuous T := continuous_fst.prodMk (((ha.comp continuous_fst).add
    (((hb.sub ha).comp continuous_fst).mul continuous_snd.subtypeVal)).subtype_mk _)
  have hV : CJets j (fun z : P × UnitSeg => U z.1 (τ z.1 z.2)) := hU.reindex hT
  let R (p : P) (q : Arc Point) := (b p - a p) • along hV p q
  have hR : CJets j R := by
    have hpair := (CJets.param (n := j) (E := Arc Point) (hb.sub ha)).prod (jets_along hV)
    exact hpair.post_smooth (g := fun z : ℝ × Arc Point => z.1 • z.2) (contDiff_fst.smul contDiff_snd)
  let H (p : P) (z : Point × Arc Point) := constCurve (X p z.1 (a p)) + J (R p z.2)
  have hH : CJets j H := by
    have hi := (hinit.comp (CJets.constant (n := j) (g := @Prod.fst Point (Arc Point)) contDiff_fst)).post_smooth
      constCurve.contDiff
    have he := (hR.comp (CJets.constant (n := j) (g := @Prod.snd Point (Arc Point)) contDiff_snd)).post_smooth
      J.contDiff
    exact (hi.prod he).post_smooth (g := fun z : Arc Point × Arc Point => z.1 + z.2)
      (contDiff_fst.add contDiff_snd)
  have hL (p : P) (x : Point) : LipschitzWith (1/2) (fun q => H p (x,q)) := by
    apply LipschitzWith.of_dist_le_mul
    intro q q'
    simp only [H, dist_eq_norm, add_sub_add_left_eq_sub]
    rw [← map_sub]
    refine (J.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) norm_J).trans ?_)
    refine (ContinuousMap.norm_le _ (mul_nonneg (NNReal.coe_nonneg (1/2)) (norm_nonneg (q-q')))).2 ?_
    intro t
    change ‖(b p - a p) • U p (τ p t) (q t) - (b p - a p) • U p (τ p t) (q' t)‖ ≤ _
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    have h₁ := (hK p _ (hτ p t.property)).dist_le_mul (q t) (q' t)
    rw [dist_eq_norm, dist_eq_norm] at h₁
    refine (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul ?_ ((q - q').norm_coe_le_norm t) (norm_nonneg _) (NNReal.coe_nonneg _)
    norm_num
    linarith only [hsmall p]
  let G (p : P) (x : Point) : Arc Point := ⟨fun r => X p x (τ p r),
    (HasDerivWithinAt.continuousOn (hX p x)).comp_continuous
      (f := fun r : UnitSeg => τ p r)
      (continuous_const.add (continuous_const.mul continuous_subtypeVal))
      (fun r => hτ p r.property)⟩
  have hG (p : P) (x : Point) : H p (x,G p x) = G p x := by
    have hd (r : ℝ) (hr : r ∈ UnitSeg) :
        HasDerivWithinAt (X p x ∘ τ p) (R p (G p x) ⟨r,hr⟩) UnitSeg r := by
      have hv : HasDerivWithinAt (τ p) (b p - a p) UnitSeg r := by
        simpa only [mul_one] using!
          ((hasDerivWithinAt_id r UnitSeg).const_mul (b p - a p)).const_add (a p)
      exact (hX p x _ (hτ p hr)).scomp r hv (hτ p)
    apply ContinuousMap.ext
    intro r
    change X p x (a p) + J (R p (G p x)) r = X p x (τ p r)
    rw [J_trajectory _ (X p x ∘ τ p) hd]
    simp only [Function.comp_apply, τ, mul_zero, add_zero, add_sub_cancel]
  have hs := jets_fixed_point hH (by norm_num : (1/2 : ℝ≥0) < 1) hL hG
  let e : UnitSeg := ⟨1,right_mem_Icc.mpr zero_le_one⟩
  let ev : Arc Point →L[ℝ] Point := ContinuousMap.evalCLM ℝ e
  have he : (fun p x => X p x (b p)) = fun p => ev ∘ G p := by
    funext p x
    change X p x (b p) = X p x (τ p 1)
    simp [τ]
  rw [he]
  exact hs.post_smooth ev.contDiff

theorem family_dyadic (hU : Families j S U)
    (hK : ∀ p, ∀ t ∈ Icc 0 S, LipschitzWith K (U p t))
    (hX : ∀ p x, Trajectory S (U p) (X p x)) (ha : Continuous a) (hb : Continuous b)
    (hai : ∀ p, a p ∈ Icc 0 S) (hbi : ∀ p, b p ∈ Icc 0 S)
    (hinit : CJets j (fun p x => X p x (a p)))
    (n : ℕ) (hbound : ∀ p, 2 * (K : ℝ) * |b p - a p| ≤ 2 ^ n) :
    CJets j (fun p x => X p x (b p)) := by
  induction n generalizing a b with
  | zero => exact family_short hU hK hX ha hb hai hbi hinit (by simpa using hbound)
  | succ n ih =>
    let m := fun p => (a p + b p) * (1/2 : ℝ)
    have hm : Continuous m := (ha.add hb).mul continuous_const
    have hmi (p) : m p ∈ Icc 0 S := by
      obtain ⟨ha₁,ha₂⟩ := hai p
      obtain ⟨hb₁,hb₂⟩ := hbi p
      unfold m
      exact ⟨by linarith, by linarith⟩
    have hhalf (p) : 2 * (K : ℝ) * |(b p - a p) / 2| ≤ 2 ^ n := by
      have h := hbound p
      rw [pow_succ] at h
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hmid : CJets j (fun p x => X p x (m p)) := by
      refine ih ha hm hai hmi hinit fun p => ?_
      rw [show m p - a p = (b p - a p) / 2 by unfold m; ring]
      exact hhalf p
    refine ih hm hb hmi hbi hmid fun p => ?_
    rw [show b p - m p = (b p - a p) / 2 by unfold m; ring]
    exact hhalf p

end Segment

/-- The two hypotheses for the global Picard problem. -/
structure Drift (S : ℝ) (K : ℝ≥0) (v : Velocity) : Prop where
  continuous : ContinuousOn v.uncurry (Icc 0 S ×ˢ (univ : Set Point))
  lip : ∀ t ∈ Icc 0 S, LipschitzWith K (v t)

namespace Drift
variable {K : ℝ≥0} {v : Velocity}

theorem through (h : Drift S K v) (a : Icc 0 S) (x : Point) :
    ∃ X, Trajectory S v X ∧ X a = x :=
  Propagator.curve_exists h.lip (fun y => h.continuous.uncurry_right y trivial) a.property x

def path (h : Drift S K v) (a : Icc 0 S) (x : Point) : ℝ → Point :=
  (h.through a x).choose

theorem path_solves (h : Drift S K v) (a : Icc 0 S) (x : Point) :
    Trajectory S v (h.path a x) :=
  (h.through a x).choose_spec.1

theorem path_start (h : Drift S K v) (a : Icc 0 S) (x : Point) :
    h.path a x a = x :=
  (h.through a x).choose_spec.2

theorem unique (h : Drift S K v) {X Y : ℝ → Point} (hx : Trajectory S v X)
    (hy : Trajectory S v Y) (a : Icc 0 S) (he : X a = Y a) : EqOn X Y (Icc 0 S) :=
  Propagator.curve_unique h.lip hx hy a.property he

theorem path_trans (h : Drift S K v) (a b c : Icc 0 S) (x : Point) :
    h.path b (h.path a x b) c = h.path a x c :=
  h.unique (h.path_solves b _) (h.path_solves a x) b (h.path_start b _) c.property

theorem path_odd (h : Drift S K v) (ho : ∀ t ∈ Icc 0 S, ∀ x, v t (-x) = -v t x)
    (a b : Icc 0 S) (x : Point) : h.path a (-x) b = -h.path a x b := by
  have ht : Trajectory S v (fun t => -h.path a x t) := by
    intro t hmem
    rw [ho t hmem]
    exact (h.path_solves a x t hmem).neg
  exact h.unique (h.path_solves a _) ht a (by rw [path_start,path_start]) b.property

/-- Variable endpoints with a common closed time interval. -/
theorem jets_path (h : ∀ p, Drift S K (U p)) (hu : Families j S U)
    {a b : P → Icc 0 S} (ha : Continuous a) (hb : Continuous b) :
    CJets j (fun p x => (h p).path (a p) x (b p)) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * (K : ℝ) * S) (show (1:ℝ) < 2 by norm_num)
  refine family_dyadic hu (fun p => (h p).lip)
    (X := fun p x => (h p).path (a p) x)
    (fun p x => (h p).path_solves _ _) ha.subtypeVal hb.subtypeVal
    (fun p => (a p).property) (fun p => (b p).property) ?_ n ?_
  · simp only [path_start]
    exact CJets.constant contDiff_id
  · intro p
    have hab : |(b p).val - (a p).val| ≤ S := by
      obtain ⟨ha₁,ha₂⟩ := (a p).property
      obtain ⟨hb₁,hb₂⟩ := (b p).property
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact (mul_le_mul_of_nonneg_left hab (by positivity)).trans hn.le

theorem path_continuous (h : Drift S K v) :
    Continuous (fun z : (Icc 0 S × Icc 0 S) × Point =>
      h.path z.1.1 z.2 z.1.2) := by
  have hu : Families 0 S (fun _ : Icc 0 S × Icc 0 S => v) := by
    apply CJets.of_continuous
    exact h.continuous.comp_continuous
      (continuous_fst.snd.subtypeVal.prodMk continuous_snd)
      (fun z => ⟨z.1.2.property,trivial⟩)
  exact (jets_path (fun _ => h) hu continuous_fst continuous_snd).continuous

end Drift

end GsqgSingular.EarlyProfile
