/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelLatticeEvolution
public import GsqgSingular.GraphLevelResponsePointwise
public import GsqgSingular.GraphLevelResponseSymmetry

@[expose] public section

/-!
# Bounds and symmetries of a moving graph

The allowance is retained in the spatial estimates. In particular it
is the product of the path norm with the allowance that must be small.
-/

noncomputable section
open Set MeasureTheory
open scoped Real ENNReal
namespace GsqgSingular.GraphLevel.Lattice
open Horizontal Horizontal.Capped Horizontal.VerticalJet ErrorMode

variable {a ε : ℝ} {G : Grid} {K : ℝ≥0∞} {W : Weights (Window a)}
    {m n : ℕ} {u : Space G K W (domain ε) m} {v : Space G K W (domain ε) n}

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 550000

theorem graph_value (ha : a ≤ 0) (u : Space G K W (domain ε) m)
    (s : Window a) (x y : ℝ) : |graph ha u ((s,x),y)| ≤ W.w s * ‖u‖ := by
  rw [graph_eq]
  refine (Complex.abs_re_le_norm _).trans ((value_le _ _ _).trans
    ((norm_component_le _ _ _ _).trans ?_))
  rw [← (synth_hasSum _ _ _).tsum_eq]
  exact wave_sum_bound u x s

theorem Evolves.graph_slope (ha : a < 0) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hm : 0 < m) (h : Evolves u v) (s : Window a) (x : ℝ) {y : ℝ} (hy : y ∈ bands ε) :
    ‖fderivWithin ℝ (graph ha.le u) (shape (Window a) (bands ε)) ((s,x),y) ((0,0),1)‖ ≤
      W.w s * ‖u‖ := by
  have hd := (h.follows ha.le).shifted_vertical (neg_pos.mpr ha) he he' hm (instant s) x hy
  dsimp only at hd
  have hs : (instant s).val - (-a) = s.val := add_sub_cancel_right _ _
  have hw : (weights W).w (instant s) = W.w s := congrArg W.w (back_instant _)
  rw [hs,neg_neg,hw] at hd
  exact hd.trans (mul_le_mul_of_nonneg_left (rebase_norm _) (W.w_pos _).le)

theorem Evolves.small (ha : a < 0) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hm : 0 < m) (h : Evolves u v) (hb : ∀ s, W.w s * ‖u‖ ≤ 1/32) :
    ∀ q ∈ shape (Window a) (bands ε), |graph ha.le u q| +
      ‖fderivWithin ℝ (graph ha.le u) (shape (Window a) (bands ε)) q ((0,0),1)‖ ≤ 1/16 := by
  rintro ⟨⟨s,x⟩,y⟩ hq
  let t : Window a := ⟨s,hq.1.1⟩
  exact (add_le_add ((graph_value ha.le u t x y).trans (hb t))
    ((h.graph_slope ha he he' hm t x hq.2).trans (hb t))).trans (by norm_num)

theorem Evolves.admissible (ha : a < 0) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hm : 0 < m) (h : Evolves u v) {φ : ℝ → ℝ} (hφ : Band.Bump ε φ)
    (hb : ∀ s, W.w s * ‖u‖ ≤ 1/32) :
    GraphLevel.Admissible ε (Window a) (signedDensity φ) (graph ha.le u) :=
  admissible_of_bump hφ he he' (h.joint ha he he' hm) (h.small ha he he' hm hb)

theorem periodic (ha : a ≤ 0) (u : Space G K W (domain ε) m) (s : Window a) (y : ℝ) :
    Function.Periodic (fun x => graph ha u ((s,x),y)) (2*π*G.N) := by
  intro x
  simp only [graph,Time.shifted,Function.comp_apply,Time.event,Time.column,
    synth_first_periodic G.positive (Weights.coeff (rebase G K W (domain ε) m u)) x]

theorem odd (ha : a ≤ 0) (s : Window a)
    (ho : ∀ (i : ℤ), ∀ y ∈ domain ε,
      value 0 (coeff u (-i) s) (-y) = -value 0 (coeff u i s) y) :
    ∀ x, ∀ y ∈ bands ε, graph ha u ((s,-x),-y) = -graph ha u ((s,x),y) := by
  have he : Time.OddAt (rebase G K W (domain ε) m u) (instant s) := by
    apply Capped.ae_iff.mpr
    intro i y hy
    rw [← G.freq_neg,rebase_coeff,rebase_coeff,ContinuousMap.comp_apply,ContinuousMap.comp_apply,
      back_instant]
    exact ho i y hy
  exact he.column_odd (neg_nonneg.mpr ha)

end GsqgSingular.GraphLevel.Lattice
