/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelLatticeRegular
public import GsqgSingular.GraphLevelResponseJoint

@[expose] public section

/-!
# Spatial derivatives of the moving graph and the fixed-x time derivative
-/

noncomputable section
open Set Filter
open scoped Topology ENNReal
namespace GsqgSingular.GraphLevel.Lattice
open Horizontal Horizontal.Capped Horizontal.VerticalJet ErrorMode

variable {a ε : ℝ} {G : Grid} {K : ℝ≥0∞} {W : Weights (Window a)}
    {m n j : ℕ} {X : Type*} [TopologicalSpace X]

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 550000

theorem joint_spatial (ha : a ≤ 0) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hj : j ≤ m) {u : X → Space G K W (domain ε) m} (hu : Continuous u)
    {s : X → Window a} (hs : Continuous s)
    {p : X → Point} (hp : Continuous p) (hy : ∀ i, (p i).2 ∈ bands ε) :
    Continuous fun i => iteratedFDerivWithin ℝ j
      (Estimates.rescale (graph ha (u i)) (s i) (W.ω (s i))) (Estimates.domain ε) (p i) := by
  have ht : Continuous fun i => instant (s i) :=
    ((continuous_subtypeVal.comp hs).add continuous_const).subtype_mk _
  have hv := (rebase G K W (domain ε) m).continuous.comp hu
  have hc := Time.joint_rescaled (neg_nonneg.mpr ha) he he' hj hv ht hp hy
  have hω (i : X) : (weights W).ω (instant (s i)) = W.ω (s i) :=
    congrArg W.ω (back_instant _)
  simp only [hω] at hc
  exact hc

theorem joint_temporal (ha : a < 0) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hj : j ≤ n) {u : X → Space G K W (domain ε) m} {v : X → Space G K W (domain ε) n}
    (hf : ∀ i, Evolves (u i) (v i)) (hv : Continuous v)
    {s : X → Window a} (hs : Continuous s)
    {p : X → Point} (hp : Continuous p) (hy : ∀ i, (p i).2 ∈ bands ε) :
    Continuous fun i => iteratedFDerivWithin ℝ j
      (Estimates.rescale (timeDerivative a (graph ha.le (u i))) (s i) (W.ω (s i)))
      (Estimates.domain ε) (p i) := by
  apply (joint_spatial ha.le he he' hj hv hs hp hy).congr
  intro i
  refine Eq.symm (iteratedFDerivWithin_congr ?_ (show p i ∈ Estimates.domain ε
    from ⟨trivial,hy i⟩) _)
  intro z hz
  exact ((hf i).time ha.le (s i) _ hz.2).derivWithin (uniqueDiffOn_Icc ha _ (s i).property)

theorem graph_sub (ha : a ≤ 0) (he : 0 < ε) (he' : ε ≤ 1/10)
    (u v : Space G K W (domain ε) m) (s : Window a) :
    Estimates.Bounded (Estimates.domain ε) m (2^m * W.w s * ‖u-v‖)
      (Estimates.rescale (graph ha u) s (W.ω s) - Estimates.rescale (graph ha v) s (W.ω s)) := by
  apply (graph_bound ha he he' (u-v) s).congr
  intro z hz
  change graph ha u ((s,W.ω s*z.1),z.2) - graph ha v ((s,W.ω s*z.1),z.2) =
    graph ha (u-v) ((s,W.ω s*z.1),z.2)
  rw [graph_eq,graph_eq,graph_eq,map_sub,value_sub,Pi.sub_apply,Complex.sub_re]

theorem uniform_dependence (ha : a ≤ 0) (he : 0 < ε) (he' : ε ≤ 1/10)
    {u : X → Space G K W (domain ε) m} (hu : Continuous u)
    (i : X) (d : ℝ) (hd : 0 < d) :
    ∀ᶠ b in 𝓝 i, ∀ s : Window a, Estimates.Bounded (Estimates.domain ε) m d
      (Estimates.rescale (graph ha (u b)) s (W.ω s) -
        Estimates.rescale (graph ha (u i)) s (W.ω s)) := by
  have hc : Continuous (fun b => (2:ℝ)^m * ‖W.w‖ * ‖u b-u i‖) :=
    continuous_const.mul (hu.sub continuous_const).norm
  have h₀ : (2:ℝ)^m * ‖W.w‖ * ‖u i-u i‖ < d := by simpa using hd
  filter_upwards [(hc.tendsto i).eventually (gt_mem_nhds h₀)] with b hb
  intro s
  apply (graph_sub ha he he' (u b) (u i) s).enlarge
  have hw : W.w s ≤ ‖W.w‖ := (le_abs_self _).trans
    (show |W.w s| ≤ ‖W.w‖ from W.w.norm_coe_le_norm s)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by positivity))
    (norm_nonneg _)).trans (le_of_lt hb)

end GsqgSingular.GraphLevel.Lattice
