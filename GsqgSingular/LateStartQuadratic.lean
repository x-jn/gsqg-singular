/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.LateStartScale
public import GsqgSingular.LateAnalyticTransfer
public import GsqgSingular.Horizontal.LatticeWeighted

@[expose] public section

/-!
# Late packet replacements in the nonlinear potential

The estimates below are in the full capped lattice with no deletions
of frequencies. All losses in the physical scale are local to the
chosen time interval.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 950000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateStart
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

def quadCost {ε : ℝ} {m : ℕ} (D : KernelData ε m) :=
  Series.constant m D.cost 8 (1/16)

theorem quadCost_nonneg {ε : ℝ} {m : ℕ} (D : KernelData ε m) : 0 ≤ quadCost D := by
  unfold quadCost Series.constant Series.majorant
  have := D.cost_nonneg
  exact tsum_nonneg fun n => by positivity

namespace Window

variable {P : Moving} {U : Set ℝ} {R L : ℝ} (c : Window P U R) (S : P.Stretch)
    {m : ℕ} {ε : ℝ} {G : Grid} {K : ℝ} (D : KernelData ε m)

theorem plain_cap (t : P.Time) : (c.weights S.plain).w t ≤ 1 := le_rfl

theorem ordinary_Q {u : P.Paths G K (domain ε) m} (hu : 8 * ‖S.toPlain u‖ < 1) :
    c.ordinary S (S.Q D u) =
      ((graph G (c.weights S.plain) D (c.plain_cap S)).nonlinear (ENNReal.ofReal K)).sum
        (c.ordinary S u) := by
  refine Capped.ext fun j => ContinuousMap.ext fun t => ?_
  rw [ordinary_coeff]
  have hv := (mul_le_mul_of_nonneg_left (c.ordinary_le S u) (by norm_num : (0:ℝ) ≤ 8)).trans_lt hu
  exact S.Q_transfer D (c.plain_cap S) hu hv _ _ rfl
    (fun i => (c.ordinary_coeff S u i t).symm) j


theorem view_mixed {f v : P.Paths G K (domain ε) m}
    (h : ‖S.toPlain f‖ + ‖S.toPlain v‖ ≤ 1/16) :
    ‖c.view S (mixed (S.Q D) f v)‖ ≤ quadCost D * ‖c.view S v‖ * ‖S.toPlain f‖ := by
  have hf : 8 * ‖S.toPlain f‖ < 1 := by linarith [norm_nonneg (S.toPlain v)]
  have hv : 8 * ‖S.toPlain v‖ < 1 := by linarith [norm_nonneg (S.toPlain f)]
  have hfv : 8 * ‖S.toPlain (f + v)‖ < 1 := by
    rw [map_add]
    linarith [norm_add_le (S.toPlain f) (S.toPlain v)]
  have hs := (add_le_add (c.ordinary_le S f) (c.ordinary_le S v)).trans h
  have hm := expansion_mixed (graph_local G _ D (c.plain_cap S)) (c.multiplier S)
    (by norm_num : (8:ℝ) * (1/16) < 1) hs
  rw [← c.clock_norm_eq S, mixed,
    map_sub (c.ordinary (G := G) (K := K) (E := domain ε) (m := m) S),
    map_sub (c.ordinary (G := G) (K := K) (E := domain ε) (m := m) S),
    c.ordinary_Q S D hfv, c.ordinary_Q S D hf, c.ordinary_Q S D hv,
    map_add (c.ordinary (G := G) (K := K) (E := domain ε) (m := m) S)]
  rw [c.clock_norm_eq] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left (c.ordinary_le S f)
    (mul_nonneg (quadCost_nonneg D) (norm_nonneg _)))

theorem view_difference {u v : P.Paths G K (domain ε) m}
    (h : ‖S.toPlain u‖ + ‖S.toPlain v‖ ≤ 1/16) :
    ‖c.view S (S.Q D u - S.Q D v)‖ ≤
      quadCost D * (‖c.view S u‖+‖c.view S v‖) * ‖c.view S (u-v)‖ := by
  have hu : 8 * ‖S.toPlain u‖ < 1 := by linarith [norm_nonneg (S.toPlain v)]
  have hv : 8 * ‖S.toPlain v‖ < 1 := by linarith [norm_nonneg (S.toPlain u)]
  have hs := (add_le_add (c.ordinary_le S u) (c.ordinary_le S v)).trans h
  have hm := expansion_difference (graph_local G _ D (c.plain_cap S)) (c.multiplier S)
    (by norm_num : (8:ℝ) * (1/16) < 1) hs
  rw [← c.clock_norm_eq S,
    map_sub (c.ordinary (G := G) (K := K) (E := domain ε) (m := m) S),
    c.ordinary_Q S D hu, c.ordinary_Q S D hv]
  rw [← map_sub (c.ordinary (G := G) (K := K) (E := domain ε) (m := m) S), c.clock_norm_eq] at hm
  exact hm.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (c.ordinary_le_view S u) (c.ordinary_le_view S v))
    (quadCost_nonneg D)) (norm_nonneg _))


include c

theorem slice_mixed (hL : 1 ≤ L)
    (hu : ∀ t : P.Time, (t:ℝ) ∈ U → S.lam t ≤ L)
    (hd : ∀ t : P.Time, (t:ℝ) ∈ U → 1 ≤ L * S.lam t)
    {f v : P.Paths G K (domain ε) m} (h : ‖S.toPlain f‖ + ‖S.toPlain v‖ ≤ 1/16) :
    P.sliceMass U (mixed (S.Q D) f v) ≤
      (L^m)^2 * quadCost D * P.sliceMass U v * ‖S.toPlain f‖ := by
  have hp := c.pos
  have hl := zero_lt_one.trans_le hL
  have hm := (c.view_mixed S D h).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (c.view_le S hL hu v) (quadCost_nonneg D)) (norm_nonneg _))
  exact (c.le_view S hL hd _).trans
    ((mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ L^m / R)).trans_eq
      (by field_simp))

theorem slice_difference (hL : 1 ≤ L)
    (hu : ∀ t : P.Time, (t:ℝ) ∈ U → S.lam t ≤ L)
    (hd : ∀ t : P.Time, (t:ℝ) ∈ U → 1 ≤ L * S.lam t)
    {u v : P.Paths G K (domain ε) m} (h : ‖S.toPlain u‖ + ‖S.toPlain v‖ ≤ 1/16) :
    P.sliceMass U (S.Q D u - S.Q D v) ≤
      R * ((L^m)^3 * quadCost D * (P.sliceMass U u + P.sliceMass U v) * P.sliceMass U (u-v)) := by
  have hp := c.pos
  have hl := zero_lt_one.trans_le hL
  have hq := quadCost_nonneg D
  have hs := mul_le_mul_of_nonneg_left
    (add_le_add (c.view_le S hL hu u) (c.view_le S hL hu v)) hq
  have hm := (c.view_difference S D h).trans (mul_le_mul hs (c.view_le S hL hu (u-v))
    (norm_nonneg _) ((by positivity : 0 ≤ quadCost D * (‖c.view S u‖ + ‖c.view S v‖)).trans hs))
  exact (c.le_view S hL hd _).trans
    ((mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ L^m / R)).trans_eq
      (by field_simp))

end Window
end GsqgSingular.LateStart
