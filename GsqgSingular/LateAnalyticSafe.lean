/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateAnalyticDefs
public import GsqgSingular.YoungStripLateWeighted
public import GsqgSingular.LateGraphCost

@[expose] public section

/-!
# Simultaneous smallness for the graph potential and the exterior compositions
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set
open scoped ENNReal

namespace GsqgSingular.LateAnalytic
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph
open LateGraph.Moving.Stretch PacketBudget

abbrev Packet (P : Moving) (ε C H l : ℝ) (m : ℕ) :=
  P.Paths (LateGraph.grid H l) (cap C l) (domain ε) m

variable {P : Moving} {ε C H l : ℝ} {m : ℕ} {S : Moving.Stretch P}
    {u v : Packet P ε C H l m}

/-- The graph series uses the true scale, while the two exterior
potentials use the unit polynomial weight. -/
def Safe (S : Moving.Stretch P) (u : Packet P ε C H l m) : Prop :=
  ‖S.toPlain u‖ ≤ 1/32 ∧ ‖YoungStrip.Late.plain P.W ε C H l m u‖ ≤ 1/32

theorem Safe.small (hu : Safe S u) : 8 * ‖S.toPlain u‖ < 1 := by linarith [hu.1]

theorem Safe.combo (hu : ‖S.toPlain u‖ ≤ 1/64) (hv : ‖S.toPlain v‖ ≤ 1/64)
    (hu' : ‖YoungStrip.Late.plain P.W ε C H l m u‖ ≤ 1/64)
    (hv' : ‖YoungStrip.Late.plain P.W ε C H l m v‖ ≤ 1/64) : Safe S (u+v) := by
  constructor
  · rw [map_add]
    linarith [norm_add_le (S.toPlain u) (S.toPlain v)]
  · have he := map_add (YoungStrip.Late.plain P.W ε C H l m) u v
    exact (congrArg norm he).le.trans ((norm_add_le _ _).trans
      ((add_le_add hu' hv').trans (by norm_num)))


theorem physical_le_plain (S : Moving.Stretch P) (u : Packet P ε C H l m) :
    ‖S.toPlain u‖ ≤ S.maxScale^m * ‖YoungStrip.Late.plain P.W ε C H l m u‖ := by
  have hp := pow_nonneg S.nonneg m
  let V := YoungStrip.Late.uniform P.W
  let G := LateGraph.grid H l
  let K := cap C l
  refine hasSum_le (fun j => ?_) (hasSum_weight _) ((hasSum_weight _).mul_left _)
  rw [coeff_toPlain]
  change weight S.plain (ENNReal.ofReal K) (G.freq j) (coeff u j) ≤
    S.maxScale^m * weight V (ENNReal.ofReal K) (G.freq j) (coeff
      (((YoungStrip.Late.normalize G (ENNReal.ofReal K) P.W).map (domain ε) m) u) j)
  rw [YoungStrip.Late.normalize_coeff]
  refine S.plainWeight_le (mul_nonneg hp (weight_nonneg ..)) fun t => ?_
  have h := (atFreq V (ENNReal.ofReal K) (G.freq j)).le_envelope
    (G.freq j) (coeff u j) t
  rw [factor_eq,show V.w t = 1 from rfl,div_one] at h
  refine (mul_le_mul_of_nonneg_left (S.of_one t (G.freq j) (coeff u j t))
    (Real.exp_pos (P.radius t * Capped.height (ENNReal.ofReal K) (G.freq j))).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h hp

theorem safe_of_plain (h : S.maxScale ^ m * ‖YoungStrip.Late.plain P.W ε C H l m u‖ ≤ 1/32) :
    Safe S u :=
  ⟨(physical_le_plain S u).trans h,
    (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ S.large)).trans h⟩

end GsqgSingular.LateAnalytic
