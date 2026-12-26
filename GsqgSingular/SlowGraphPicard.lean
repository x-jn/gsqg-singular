/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Picard convergence on a closed ball

All estimates are for the given map on its given ball. No extension of a
local Lipschitz estimate to large, potentially divergent series is used.
-/

noncomputable section
open Set Filter
open scoped Topology NNReal
namespace GsqgSingular.SlowGraph

variable {X : Type*} [NormedAddCommGroup X] {r : ℝ} {Φ : X → X}

structure HalfStep (Φ : X → X) (r : ℝ) : Prop where
  radius : 0 ≤ r
  small : ‖Φ 0‖ ≤ r/2
  slope : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖Φ x - Φ y‖ ≤ (1/2:ℝ) * ‖x-y‖

namespace HalfStep

variable (h : HalfStep Φ r)
include h

theorem maps {x : X} (hx : ‖x‖ ≤ r) : ‖Φ x‖ ≤ r := by
  have hd := h.slope x 0 hx (by simpa using h.radius)
  rw [sub_zero] at hd
  have he := norm_add_le (Φ x - Φ 0) (Φ 0)
  rw [sub_add_cancel] at he
  linarith only [hd, he, h.small, hx]

theorem bounded (n : ℕ) : ‖Φ^[n] 0‖ ≤ r := by
  induction n with
  | zero => simpa using h.radius
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact h.maps ih

theorem unique {x y : X} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r)
    (fx : Φ x = x) (fy : Φ y = y) : x = y := by
  have hd := h.slope x y hx hy
  rw [fx, fy] at hd
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))

theorem estimate {x : X} (hx : ‖x‖ ≤ r) (fx : Φ x = x) (n : ℕ) :
    ‖Φ^[n] 0 - x‖ ≤ (1/2 : ℝ)^n * r := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have hd := h.slope (Φ^[n] 0) x (h.bounded n) hx
    rw [fx] at hd
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact hd.trans (mul_le_mul_of_nonneg_left ih (by norm_num))

variable [CompleteSpace X]

theorem converge : ∃ x : X, ‖x‖ ≤ r ∧ Φ x = x ∧
    Tendsto (fun n => Φ^[n] 0) atTop (𝓝 x) := by
  let ball : Set X := {x | ‖x‖ ≤ r}
  have hc : IsClosed ball := isClosed_le continuous_norm continuous_const
  let : CompleteSpace ball := hc.completeSpace_coe
  let z : ball := ⟨0, show ‖(0:X)‖ ≤ r by simpa using h.radius⟩
  let : Nonempty ball := ⟨z⟩
  let step : ball → ball := fun x => ⟨Φ x.val, h.maps x.property⟩
  have hh : ContractingWith (1/2) step := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (Φ x.val) (Φ y.val) ≤ ((1/2 : ℝ≥0) : ℝ) * dist x.val y.val
    rw [dist_eq_norm, dist_eq_norm]
    simpa using h.slope x.val y.val x.property y.property
  let y := ContractingWith.fixedPoint step hh
  have fy : step y = y := hh.fixedPoint_isFixedPt
  refine ⟨y.val,y.property,congrArg Subtype.val fy,?_⟩
  have he (n : ℕ) : (step^[n] z).val = Φ^[n] 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact congrArg Φ ih
  have ht := (continuous_subtypeVal.tendsto y).comp (hh.tendsto_iterate_fixedPoint z)
  exact ht.congr' (Eventually.of_forall he)


/-- The chosen solution is independent of the proof of smallness. -/
def solution : X := Classical.choose h.converge

theorem norm_solution : ‖h.solution‖ ≤ r := (Classical.choose_spec h.converge).1

theorem fixed : Φ h.solution = h.solution := (Classical.choose_spec h.converge).2.1

theorem tendsto : Tendsto (fun n => Φ^[n] 0) atTop (𝓝 h.solution) :=
  (Classical.choose_spec h.converge).2.2

theorem fixed_le (x : X) (hx : ‖x‖ ≤ r) : ‖h.solution - x‖ ≤ 2 * ‖Φ x - x‖ := by
  have hd := h.slope h.solution x h.norm_solution hx
  rw [h.fixed] at hd
  have he := norm_add_le (h.solution - Φ x) (Φ x - x)
  rw [sub_add_sub_cancel] at he
  linarith only [hd, he]

theorem solution_le : ‖h.solution‖ ≤ 2 * ‖Φ 0‖ := by
  simpa using h.fixed_le 0 (by simpa using h.radius)

/-- A closed condition preserved on the ball holds on the fixed path. -/
theorem invariant {s : Set X} (hs : IsClosed s) (h0 : 0 ∈ s)
    (hp : ∀ x ∈ s, ‖x‖ ≤ r → Φ x ∈ s) : h.solution ∈ s := by
  have hi (n : ℕ) : Φ^[n] 0 ∈ s := by
    induction n with
    | zero => exact h0
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hp _ ih (h.bounded n)
  exact hs.mem_of_tendsto h.tendsto (Eventually.of_forall hi)

/-- The solutions at two orders agree if the lower-order projection
commutes with the Picard step on the ball. -/
theorem project {Y : Type*} [NormedAddCommGroup Y] [CompleteSpace Y] {Ψ : Y → Y}
    (g : HalfStep Ψ r) (p : X → Y)
    (hn : ∀ x, ‖p x‖ ≤ ‖x‖)
    (he : ∀ x, ‖x‖ ≤ r → p (Φ x) = Ψ (p x)) :
    p h.solution = g.solution := by
  apply g.unique ((hn _).trans h.norm_solution) g.norm_solution _ g.fixed
  rw [← he _ h.norm_solution, h.fixed]

end HalfStep
end GsqgSingular.SlowGraph
