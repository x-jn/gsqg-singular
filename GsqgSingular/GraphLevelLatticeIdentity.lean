/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelLatticeRegular
public import GsqgSingular.GraphLevelIdentity

@[expose] public section

/-!
# The full level identity on a capped lattice

The bound for the horizontal derivative uses the actual scale ω(s).
The compact time interval then supplies a common bound, including
the one-sided time endpoints.
-/

noncomputable section
open Set Filter
open scoped ENNReal
namespace GsqgSingular.GraphLevel.Lattice
open Horizontal Horizontal.Capped Horizontal.VerticalJet

variable {a ε : ℝ} {m n : ℕ} {G : Grid} {K : ℝ≥0∞} {W : Weights (Window a)}
    {u : Space G K W (domain ε) m} {v : Space G K W (domain ε) n}
    {κ : ℝ → ℝ → ℝ} {φ lam : ℝ → ℝ}

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 500000

theorem Evolves.horizontal_bound (ha : a < 0) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hm : 0 < m) (h : Evolves u v) (s : Window a) :
    HorizontalBound (Window a) ε (graph ha.le u) s (W.w s * ‖u‖ / W.ω s) := by
  have hn : 0+1 ≤ m := hm
  intro x y hy
  let Z := graph ha.le u
  have hd : deriv (fun r => Z ((s,r),y)) x =
      fderivWithin ℝ Z (shape (Window a) (bands ε)) ((s,x),y) ((0,1),0) :=
    (((h.joint ha he he' hm).differentiableOn one_ne_zero _ ⟨⟨s.property,trivial⟩,hy⟩).hasFDerivWithinAt.comp_hasDerivAt
       (t := shape (Window a) (bands ε)) x
      (((hasDerivAt_const x s.val).prodMk (hasDerivAt_id' x)).prodMk (hasDerivAt_const x y))
      (Eventually.of_forall (fun _ => ⟨⟨s.property,trivial⟩,hy⟩))).deriv
  unfold Z at hd
  rw [← hd,(horizontal ha.le hn u s x hy).deriv,Real.norm_eq_abs,abs_div,
    abs_of_pos (W.ω_pos s)]
  exact div_le_div_of_nonneg_right ((graph_value ha.le (dx hn u) s x y).trans
    (mul_le_mul_of_nonneg_left (dx_norm hn u) (W.w_pos s).le)) (W.ω_pos s).le

theorem Evolves.identity (ha : a < 0) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hm : 0 < m) (h : Evolves u v) (hφ : Band.Bump ε φ)
    (hsmall : ∀ s, W.w s * ‖u‖ ≤ 1/32) (hK : StripKernel κ)
    (hl : ContDiffOn ℝ 1 lam (Window a)) :
    Identity (Window a) ε φ lam (graph ha.le u) κ
      (scalarPath (signedDensity φ) lam (graph ha.le u)) := by
  let M : C(Window a,ℝ) := ⟨fun s => W.w s * ‖u‖ / W.ω s,
    (W.w.continuous.mul continuous_const).div W.ω.continuous (fun s => (W.ω_pos s).ne')⟩
  refine (h.admissible ha he he' hm hφ hsmall).identity hφ (uniqueDiffOn_Icc ha) hl hK
    (norm_nonneg M) ?_
  intro t ht x y hy
  let s : Window a := ⟨t,ht⟩
  have hb : M s ≤ ‖M‖ :=
    (le_abs_self _).trans (show |M s| ≤ ‖M‖ from M.norm_coe_le_norm s)
  exact (h.horizontal_bound ha he he' hm s x y hy).trans hb

end GsqgSingular.GraphLevel.Lattice
