/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.YoungStripSequence
public import GsqgSingular.YoungStripProduct
public import GsqgSingular.GraphLevelErrorAnalytic

@[expose] public section

/-!
# Composition by the exterior field in the full lattice algebra

The constant depends only on the jet order and an upper bound on the
horizontal scale. Neither reality nor symmetry enters the estimates.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set
open scoped ENNReal
namespace GsqgSingular.YoungStrip
open Horizontal Horizontal.VerticalJet

open Horizontal.Capped
open PeriodicYoung (Controlled modes Small)
open scoped Topology

def degreeCost (b : ℝ) (m : ℕ) := (m+1 : ℝ) * latticeCost b m

def valueCost (b : ℝ) (m : ℕ) :=
  Series.majorant m (degreeCost b m) 16 (1/32)

def changeCost (b : ℝ) (m : ℕ) :=
  Series.majorant (m+1) (degreeCost b m * 2^m * 16) 16 (1/32)

def constant (b : ℝ) (m : ℕ) := max 1 (max (valueCost b m) (changeCost b m))

theorem constant_pos (b : ℝ) (m : ℕ) : 0 < constant b m :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

theorem value_le_constant (b : ℝ) (m : ℕ) : valueCost b m ≤ constant b m :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem change_le_constant (b : ℝ) (m : ℕ) : changeCost b m ≤ constant b m :=
  (le_max_right _ _).trans (le_max_right _ _)

theorem degreeCost_pos (b : ℝ) (m : ℕ) : 0 < degreeCost b m :=
  mul_pos (by positivity) (latticeCost_pos _ _)

variable {X : Type*} [TopologicalSpace X]
    {S R l b α δ ε B : ℝ} {m : ℕ} {G : Grid}
    {W : Weights (Icc (0:ℝ) S)} {f : X → Path}

namespace Plan

variable (P : Plan α δ ε l b G W) (H : Controlled α δ S l R m G.N f)
    {u v : Lattice G W ε m}

def expand (row : ℕ → Lattice G W ε m) :
    FormalMultilinearSeries ℂ (Lattice G W ε m) (Lattice G W ε m) :=
  fun n => multiply n (domain_geometry P.thickness P.thin).1
    (domain_geometry P.thickness P.thin).2 P.fits (row n)

theorem expand_sub (A D : ℕ → Lattice G W ε m) :
    P.expand (A-D) = P.expand A - P.expand D := by
  funext n
  exact map_sub (multiply n (domain_geometry P.thickness P.thin).1
    (domain_geometry P.thickness P.thin).2 P.fits) (A n) (D n)

theorem expand_bound (hB : 0 ≤ B) {A : ℕ → Lattice G W ε m}
    (ha : ∀ n, ‖A n‖ ≤ latticeCost b m * 16^n * B) :
    Series.Bound (P.expand A) m (degreeCost b m * B) 16 := by
  refine ⟨mul_nonneg (degreeCost_pos _ _).le hB,by norm_num,fun n => ?_⟩
  refine (multiply_norm n _ _ P.fits (A n)).trans ?_
  refine (mul_le_mul_of_nonneg_left (ha n)
    (by positivity : 0 ≤ (m+1 : ℝ)*(n+1 : ℝ)^m)).trans_eq ?_
  unfold degreeCost
  ring

def expansion (z : X) := P.expand (P.row H z)

theorem expansion_bound (z : X) :
    Series.Bound (P.expansion H z) m (degreeCost b m * Real.exp (-R/2)) 16 :=
  P.expand_bound (Real.exp_pos _).le (P.row_bound H z)

theorem expansion_sub (z z' : X)
    (h : Bounded S l m G.N (modes α δ (f z) - modes α δ (f z')) B) :
    Series.Bound (P.expansion H z - P.expansion H z') m (degreeCost b m * B) 16 := by
  rw [expansion, expansion, ← P.expand_sub]
  exact P.expand_bound (h.cost_nonneg P.time) (fun n => P.row_sub H z z' n h)

def compose (z : X) := (P.expansion H z).sum

theorem analytic (z : X) (hu : ‖u‖ ≤ 1/32) :
    AnalyticAt ℂ (P.compose H z) u :=
  (P.expansion_bound H z).analytic (by linarith)

theorem compose_sum (z : X) (hu : ‖u‖ ≤ 1/32) :
    HasSum (fun n => P.expansion H z n (fun _ => u)) (P.compose H z u) :=
  (P.expansion H z).hasSum (x := u) (by
    simpa using (P.expansion_bound H z).in_radius (x := u) (by linarith))

theorem compose_le (z : X) (hu : ‖u‖ ≤ 1/32) :
    ‖P.compose H z u‖ ≤ constant b m * Real.exp (-R/2) := by
  refine ((P.expansion_bound H z).sum_le (by norm_num) hu).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (value_le_constant b m) (Real.exp_pos _).le)
  unfold valueCost Series.majorant
  rw [← tsum_mul_right]
  exact le_of_eq (tsum_congr fun _ => by ring)

theorem compose_lipschitz (z : X) (hu : ‖u‖ ≤ 1/32) (hv : ‖v‖ ≤ 1/32) :
    ‖P.compose H z u - P.compose H z v‖ ≤
      constant b m * Real.exp (-R/2) * ‖u-v‖ := by
  refine (GraphLevel.ErrorMode.Family.series_lipschitz
    (P.expansion_bound H z) (by norm_num) hu hv).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (change_le_constant b m) (Real.exp_pos _).le)
  unfold changeCost Series.majorant
  rw [← tsum_mul_right]
  exact le_of_eq (tsum_congr fun _ => by ring)

theorem compose_param (z z' : X) (hu : ‖u‖ ≤ 1/32)
    (h : Bounded S l m G.N (modes α δ (f z) - modes α δ (f z')) B) :
    ‖P.compose H z u - P.compose H z' u‖ ≤ constant b m * B := by
  let q := P.expansion H z - P.expansion H z'
  have hq := P.expansion_sub H z z' h
  have he : q.sum u = P.compose H z u - P.compose H z' u := by
    have hsum := q.hasSum (x := u) (by simpa [q] using hq.in_radius (x := u) (by linarith))
    exact hsum.unique ((P.compose_sum H z hu).sub (P.compose_sum H z' hu))
  rw [← he]
  refine (hq.sum_le (by norm_num) hu).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (value_le_constant b m) (h.cost_nonneg P.time))
  unfold valueCost Series.majorant
  rw [← tsum_mul_right]
  exact le_of_eq (tsum_congr fun _ => by ring)

theorem eval_sum (z : X) (hu : ‖u‖ ≤ 1/32) (x : ℝ) (t : Icc (0:ℝ) S) (y : domain ε) :
    HasSum (fun n => eval G ∞ W m x t y (P.row H z n) *
      eval G ∞ W m x t y u ^ n) (eval G ∞ W m x t y (P.compose H z u)) := by
  refine ((eval G ∞ W m x t y).hasSum (P.compose_sum H z hu)).congr_fun ?_
  intro n
  exact (eval_multiply n (domain_geometry P.thickness P.thin).1
    (domain_geometry P.thickness P.thin).2 P.fits (P.row H z n) u x t y).symm

end Plan
end GsqgSingular.YoungStrip
