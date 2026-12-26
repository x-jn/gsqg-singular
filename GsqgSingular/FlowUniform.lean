/- Jianuo Xu, 2026. CC BY 4.0.
   The characteristic comparison adapts Gsqg/FlowContinuity.lean of
   x-jn/gsqg-blowup at 5315524442723829cee65b04dccfa85617ac1f0a. -/
module

public import GsqgSingular.FlowProfiles
public import Mathlib.Analysis.ODE.Gronwall

@[expose] public section

/-!
# Uniform estimates for the two-time flow

A quantitative comparison on any time segment works in either orientation.
For all higher derivatives we give maps with values in the uniform norm on
the cell and the entire closed time domain. On compact parameter families
these maps are uniformly continuous.
-/

noncomputable section
open Set Filter
open scoped NNReal Topology
namespace GsqgSingular.TorusFlow

variable {S a b ε : ℝ} {K : ℝ≥0} {u v : Velocity} {X Y : ℝ → Point}

/-- The Lipschitz bound is needed only for the reference vector field. -/
theorem trajectory_comparison (ha : a ∈ Icc 0 S) (hb : b ∈ Icc 0 S)
    (hX : Trajectory S u X) (hY : Trajectory S v Y)
    (hK : ∀ t ∈ Icc 0 S, LipschitzWith K (u t))
    (he : ∀ t ∈ Icc 0 S, ∀ z, dist (u t z) (v t z) ≤ ε) :
    dist (X b) (Y b) ≤ gronwallBound (dist (X a) (Y a)) (|b-a| * K) (|b-a| * ε) 1 := by
  let τ (r : ℝ) := a + (b - a) * r
  let F (r : ℝ) := X (τ r) - Y (τ r)
  let D (r : ℝ) := (b - a) • (u (τ r) (X (τ r)) - v (τ r) (Y (τ r)))
  have hm : MapsTo τ (Icc 0 1) (Icc 0 S) := FlowSmooth.rescale_mem ha hb
  have hc : ContinuousOn F (Icc 0 1) := by
    have hτ : ContinuousOn τ (Icc 0 1) :=
      continuousOn_const.add (continuousOn_const.mul continuousOn_id)
    exact ((HasDerivWithinAt.continuousOn hX).comp hτ hm).sub
      ((HasDerivWithinAt.continuousOn hY).comp hτ hm)
  have hd (r : ℝ) (hr : r ∈ Ico 0 1) : HasDerivWithinAt F (D r) (Ici r) r := by
    have ht := hm (Ico_subset_Icc_self hr)
    have hτ : HasDerivWithinAt τ (b - a) (Icc 0 1) r := by
      simpa only [mul_one] using!
        ((hasDerivWithinAt_id r (Icc 0 1)).const_mul (b - a)).const_add a
    exact (((hX _ ht).sub (hY _ ht)).scomp r hτ hm).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hr)
  have hbound (r : ℝ) (hr : r ∈ Ico 0 1) :
      ‖D r‖ ≤ |b-a| * K * ‖F r‖ + |b-a| * ε := by
    have ht := hm (Ico_subset_Icc_self hr)
    unfold D F
    rw [norm_smul, Real.norm_eq_abs, ← dist_eq_norm, ← dist_eq_norm,
      mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left ((dist_triangle _ (u (τ r) (Y (τ r))) _).trans
      (add_le_add ((hK _ ht).dist_le_mul _ _) (he _ ht _))) (abs_nonneg _)
  have H := norm_le_gronwallBound_of_norm_deriv_right_le hc hd le_rfl hbound 1
    (right_mem_Icc.mpr zero_le_one)
  simpa only [F, τ, mul_zero, add_zero, sub_zero, mul_one, add_sub_cancel, ← dist_eq_norm] using H

theorem flow_comparison (h : Regular S u) (k : Regular S v) (a b : Icc 0 S)
    (hK : ∀ t ∈ Icc 0 S, LipschitzWith K (u t))
    (he : ∀ t ∈ Icc 0 S, ∀ z, dist (u t z) (v t z) ≤ ε) (x y : Point) :
    dist (flow h a b x) (flow k a b y) ≤
      gronwallBound (dist x y) (|b.val-a.val| * K) (|b.val-a.val| * ε) 1 := by
  have hd := trajectory_comparison a.property b.property (trace_solves h a x)
    (trace_solves k a y) hK he
  rw [trace_start, trace_start] at hd
  exact hd

open SmoothStability

/-- The two component derivatives of the displacement. -/
def flowJet (hS : 0 < S) (w : List Bool) :
    C(Velocities S, C(Times S, C(cell, ℝ) × C(cell, ℝ))) := by
  let f (z : Velocities S × Times S) := flowMap hS z.1 z.2
  have hc : Continuous f := ((flowMap hS).continuous.comp continuous_fst).eval continuous_snd
  exact ContinuousMap.curry ⟨_, ((continuous_jet w).comp hc.fst).prodMk
    ((continuous_jet w).comp hc.snd)⟩

theorem flowJet_apply (hS : 0 < S) (w : List Bool) (v : Velocities S) (t : Times S) :
    flowJet hS w v t = (jet w (flowMap hS v t).1, jet w (flowMap hS v t).2) := rfl

/-- Uniform spatial derivatives of a transported profile. -/
def passiveJet (hS : 0 < S) (w : List Bool) :
    C(Velocities S × Smooth, C(Icc (0:ℝ) S, C(cell, ℝ))) :=
  ContinuousMap.curry ⟨_, (continuous_jet w).comp
    (((passiveMap hS).continuous.comp continuous_fst).eval continuous_snd)⟩

theorem passiveJet_apply (hS : 0 < S) (w : List Bool)
    (v : Velocities S) (g : Smooth) (t : Icc 0 S) :
    passiveJet hS w (v,g) t = jet w (passiveMap hS (v,g) t) := rfl

variable {P : Type*} [UniformSpace P] [CompactSpace P]

theorem uniform_flowJet (hS : 0 < S) (w : List Bool) {V : P → Velocities S}
    (hv : Continuous V) : UniformContinuous (fun p => flowJet hS w (V p)) :=
  CompactSpace.uniformContinuous_of_continuous ((flowJet hS w).continuous.comp hv)

theorem uniform_passiveJet (hS : 0 < S) (w : List Bool)
    {V : P → Velocities S} {G : P → Smooth} (hv : Continuous V) (hg : Continuous G) :
    UniformContinuous (fun p => passiveJet hS w (V p, G p)) :=
  CompactSpace.uniformContinuous_of_continuous
    ((passiveJet hS w).continuous.comp (hv.prodMk hg))

end GsqgSingular.TorusFlow
