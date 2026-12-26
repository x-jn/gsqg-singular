/- Jianuo Xu, 2026. CC BY 4.0.
   Rescaling and subdivision adapted from Gsqg/FlowSmooth.lean of
   x-jn/gsqg-blowup at 5315524442723829cee65b04dccfa85617ac1f0a. -/
module

public import GsqgSingular.FlowParametric
public import GsqgSingular.TorusFlow

@[expose] public section

/-!
# Smooth spatial dependence for time-continuous velocities

Any continuous family of spatially smooth periodic vector fields on a
closed time interval gives a continuous family of spatially smooth flows.
The observation time and the starting time may both vary continuously.
The parameter space itself need not be compact.
-/

noncomputable section
open Set Filter
open scoped ContDiff NNReal Topology

namespace GsqgSingular.TorusFlow
open FlowSmooth FlowIntegral

variable {P : Type*} [TopologicalSpace P] {S : ℝ} {U : P → Velocity}

theorem Family.param {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {c : P → F} (hc : Continuous c) :
    Family (fun p => fun _ : E => c p) := by
  intro n
  cases n with
  | zero => exact Jets.zero (fun _ => contDiff_const) (hc.comp continuous_fst)
  | succ n =>
    refine Jets.succ (fun _ => contDiff_const) (hc.comp continuous_fst) ?_
    have he : (fun p => fderiv ℝ (fun _ : E => c p)) =
        fun _ : P => fun _ : E => (0 : E →L[ℝ] F) := by
      funext p x
      exact (hasFDerivAt_const (𝕜 := ℝ) (c p) x).fderiv
    rw [he]
    exact Jets.constant contDiff_const

theorem Family.of_local {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : P → E → F}
    (hl : ∀ p, ∃ D ∈ 𝓝 p, Family (fun q : D => f q.val)) : Family f := by
  intro n
  constructor
  · intro p
    obtain ⟨D, hD, h⟩ := hl p
    exact h.slice ⟨p,mem_of_mem_nhds hD⟩
  · intro m hm
    rw [continuous_iff_continuousAt]
    intro z
    obtain ⟨D, hD, h⟩ := hl z.1
    apply ContinuousOn.continuousAt (s := D ×ˢ (univ : Set E)) _ (prod_mem_nhds hD univ_mem)
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((h n).jet m hm).comp
      (((continuous_subtypeVal.fst).subtype_mk (fun x => x.property.1)).prodMk
        continuous_subtypeVal.snd)

/-- Velocity and all its spatial derivatives depend continuously on
the parameter, time and spatial position. -/
abbrev VelocityFamily (S : ℝ) (U : P → Velocity) : Prop :=
  Family (fun z : P × Icc 0 S => U z.1 z.2)

/-- Obtain a Lipschitz constant uniform over a neighbourhood of any given
parameter, in addition to all times and points in the lifted plane. -/
theorem local_lipschitz (h : ∀ p, Regular S (U p)) (hc : VelocityFamily S U) (p : P) :
    ∃ D ∈ 𝓝 p, ∃ K : ℝ≥0, ∀ q ∈ D, ∀ t ∈ Icc 0 S, LipschitzWith K (U q t) := by
  let Z := Icc 0 S × cell
  have : CompactSpace cell := isCompact_iff_compactSpace.mp Gradient.cell_compact
  let F (q : P) (z : Z) := ‖fderiv ℝ (U q z.1) z.2‖
  have hc' : Continuous F.uncurry :=
    hc.deriv.continuous.norm.comp
      ((continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd.subtypeVal)
  let B := ContinuousMap.curry (⟨F.uncurry,hc'⟩ : C(P × Z, ℝ))
  let C := ‖B p‖ + 1
  have hD : {q | ‖B q‖ < C} ∈ 𝓝 p := B.continuous.norm.continuousAt.preimage_mem_nhds
    (gt_mem_nhds (show ‖B p‖ < C from lt_add_one _))
  refine ⟨_, hD, C.toNNReal, fun q hq t ht =>
    lipschitzWith_of_nnNorm_fderiv_le ((h q).differentiable t ht) (fun x => ?_)⟩
  obtain ⟨y, hy, k, rfl⟩ := Quotient.exists_cell x
  rw [Quotient.periodic_fderiv ((h q).periodic t ht)]
  have he : ‖fderiv ℝ (U q t) y‖ ≤ ‖B q‖ :=
    le_trans (le_abs_self _) ((B q).norm_coe_le_norm (⟨t,ht⟩,⟨y,hy⟩))
  exact he.trans ((show ‖B q‖ < C from hq).le.trans (Real.le_coe_toNNReal C))

section Segment
variable {a b : P → ℝ} {K : ℝ≥0} {X : P → Point → ℝ → Point}

/-- A short time step with continuously varying endpoints and velocities. -/
theorem family_short (hU : VelocityFamily S U)
    (hK : ∀ p, ∀ t ∈ Icc 0 S, LipschitzWith K (U p t))
    (hX : ∀ p x, Trajectory S (U p) (X p x)) (ha : Continuous a) (hb : Continuous b)
    (hai : ∀ p, a p ∈ Icc 0 S) (hbi : ∀ p, b p ∈ Icc 0 S)
    (hinit : Family (fun p x => X p x (a p)))
    (hsmall : ∀ p, 2 * (K : ℝ) * |b p - a p| ≤ 1) :
    Family (fun p x => X p x (b p)) := by
  let τ (p : P) (r : ℝ) := a p + (b p - a p) * r
  have hτ (p : P) : MapsTo (τ p) UnitSeg (Icc 0 S) := rescale_mem (hai p) (hbi p)
  let T (z : P × UnitSeg) : P × Icc 0 S := (z.1, ⟨τ z.1 z.2,hτ z.1 z.2.property⟩)
  have hT : Continuous T := continuous_fst.prodMk (((ha.comp continuous_fst).add
    (((hb.sub ha).comp continuous_fst).mul continuous_snd.subtypeVal)).subtype_mk _)
  have hV : Family (fun z : P × UnitSeg => U z.1 (τ z.1 z.2)) := hU.reindex hT
  let R (p : P) (q : Arc Point) := (b p - a p) • along hV p q
  have hR : Family R := by
    have hpair := (Family.param (E := Arc Point) (hb.sub ha)).prod (family_along hV)
    exact hpair.post (g := fun z : ℝ × Arc Point => z.1 • z.2) (contDiff_fst.smul contDiff_snd)
  let H (p : P) (z : Point × Arc Point) := constCurve (X p z.1 (a p)) + J (R p z.2)
  have hH : Family H := by
    have hi := (hinit.comp (Family.constant (g := @Prod.fst Point (Arc Point)) contDiff_fst)).post
      constCurve.contDiff
    have he := (hR.comp (Family.constant (g := @Prod.snd Point (Arc Point)) contDiff_snd)).post
      J.contDiff
    exact (hi.prod he).post (g := fun z : Arc Point × Arc Point => z.1 + z.2)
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
  have hs := family_fixed_point hH (by norm_num : (1/2 : ℝ≥0) < 1) hL hG
  let e : UnitSeg := ⟨1,right_mem_Icc.mpr zero_le_one⟩
  let ev : Arc Point →L[ℝ] Point := ContinuousMap.evalCLM ℝ e
  have he : (fun p x => X p x (b p)) = fun p => ev ∘ G p := by
    funext p x
    change X p x (b p) = X p x (τ p 1)
    simp [τ]
  rw [he]
  exact hs.post ev.contDiff

theorem family_dyadic (hU : VelocityFamily S U)
    (hK : ∀ p, ∀ t ∈ Icc 0 S, LipschitzWith K (U p t))
    (hX : ∀ p x, Trajectory S (U p) (X p x)) (ha : Continuous a) (hb : Continuous b)
    (hai : ∀ p, a p ∈ Icc 0 S) (hbi : ∀ p, b p ∈ Icc 0 S)
    (hinit : Family (fun p x => X p x (a p)))
    (n : ℕ) (hbound : ∀ p, 2 * (K : ℝ) * |b p - a p| ≤ 2 ^ n) :
    Family (fun p x => X p x (b p)) := by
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
    have hmid : Family (fun p x => X p x (m p)) := by
      refine ih ha hm hai hmi hinit fun p => ?_
      rw [show m p - a p = (b p - a p) / 2 by unfold m; ring]
      exact hhalf p
    refine ih hm hb hmi hbi hmid fun p => ?_
    rw [show b p - m p = (b p - a p) / 2 by unfold m; ring]
    exact hhalf p

end Segment

/-- Smoothness with continuous external parameters on arbitrary time
segments and in both orientations. -/
theorem family_flow (h : ∀ p, Regular S (U p)) (hU : VelocityFamily S U)
    {a b : P → Icc 0 S} (ha : Continuous a) (hb : Continuous b) :
    Family (fun p => (flow (h p) (a p) (b p) : Point → Point)) := by
  apply Family.of_local
  intro p
  obtain ⟨D, hD, K, hK⟩ := local_lipschitz h hU p
  refine ⟨D, hD, ?_⟩
  have hc : VelocityFamily S (fun q : D => U q.val) :=
    hU.reindex (a := fun z : D × Icc 0 S => (z.1.val,z.2))
      (continuous_fst.subtypeVal.prodMk continuous_snd)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * (K : ℝ) * S) (show (1:ℝ) < 2 by norm_num)
  refine family_dyadic hc (fun q => hK q.val q.property)
    (X := fun q x => tracePath (h q.val) (a q.val) x)
    (fun q x => trace_solves _ _ x) ((ha.comp continuous_subtypeVal).subtypeVal)
    ((hb.comp continuous_subtypeVal).subtypeVal) (fun q => (a q.val).property)
    (fun q => (b q.val).property) ?_ n ?_
  · simp only [Function.comp_apply, trace_start]
    exact Family.constant contDiff_id
  · intro q
    obtain ⟨ha₁,ha₂⟩ := (a q.val).property
    obtain ⟨hb₁,hb₂⟩ := (b q.val).property
    simp only [Function.comp_apply]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩)
      (by positivity : 0 ≤ 2 * (K : ℝ))).trans hn.le

/-- In particular, no time derivatives are needed to have spatially
smooth mutually inverse flow maps. -/
theorem flow_spatial {u : Velocity} (h : Regular S u)
    (hc : Family (fun t : Icc 0 S => u t)) (a b : Icc 0 S) :
    ContDiff ℝ ∞ (flow h a b) ∧ ContDiff ℝ ∞ (flow h a b).symm := by
  have H (r s : Icc 0 S) : ContDiff ℝ ∞ (flow h r s) :=
    (family_flow (P := Unit) (U := fun _ => u) (fun _ => h)
      (hc.reindex continuous_snd) (continuous_const (y := r)) (continuous_const (y := s))).slice ()
  exact ⟨H a b, H b a⟩

/-- Regularity of the inverse labels together with any continuously
varying family of smooth initial profiles. -/
theorem family_passive (h : ∀ p, Regular S (U p)) (hU : VelocityFamily S U)
    {g : P → Field} (hg : Family g) :
    Family (fun z : P × Icc 0 S => passive (h z.1) (g z.1) z.2) := by
  have hv : VelocityFamily S (fun z : P × Icc 0 S => U z.1) :=
    hU.reindex (a := fun z : (P × Icc 0 S) × Icc 0 S => (z.1.1,z.2))
      (continuous_fst.fst.prodMk continuous_snd)
  have h0 : Continuous (fun z : P × Icc 0 S => start (h z.1)) :=
    continuous_induced_rng.mpr continuous_const
  have hf := family_flow (fun z : P × Icc 0 S => h z.1) hv continuous_snd h0
  have he : (fun z : P × Icc 0 S => passive (h z.1) (g z.1) z.2) =
      fun z => g z.1 ∘ flow (h z.1) z.2 (start (h z.1)) := by
    funext z
    rw [passive, back_eq _ z.2.property]
  rw [he]
  exact (hg.reindex continuous_fst).comp hf

end GsqgSingular.TorusFlow
