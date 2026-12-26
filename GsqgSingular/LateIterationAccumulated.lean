/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationTraceSum
public import GsqgSingular.LateIterationOutput
public import GsqgSingular.LateProfileMargins

@[expose] public section

/-!
# All-order continuity of the accumulated correction

The geometric threshold is independent of the requested derivative
order. The number of updates is fixed before comparing parameters.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
open scoped Real ENNReal Topology
namespace GsqgSingular.TrialChoice.Responses
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

open MeasureTheory Propagator LateIteration StripTimes PacketBudget
open Band (density)
open scoped ComplexConjugate

variable {α ε R c₀ d l M J : ℝ} {φ χ : ℝ → ℝ}
  {H : ℕ → ℝ} {w : StripProfile α ε φ} {σ : Band.Scales (α-1) R ε}
  [IsProbabilityMeasure (density φ)]
  {I : Type} [TopologicalSpace I] {Z : Program w σ c₀ d H}
  {W : Z.Cell l} {D : I → Motion (nextScale l) (clockPower α)}
  (v : Responses W D)

variable (hχ : GraphKernel.Window χ)
  (Bhat : ∀ i, C(Icc (D i).s (0:ℝ),ℝ))
  (E₀ E₁ : exterior D ε M J) (f : input D ε M J)

variable {B : ℕ → ℝ} {t : ℝ} {n : ℕ}

theorem trace_room (ha : 1 < α) (hu : α < 2) (hM : 0 ≤ M) (hJ : 0 ≤ J) :
    ∀ᶠ l : ℝ in atTop, 1 ≤ radius α 30 l ∧
      LateProfile.Primitive.radius (radius α 30 l) (rounds (mass M l)) <
        (grid J l).period / 2 := by
  filter_upwards [cell_step ha hu hJ hM,LateProfile.period_room ha hu hJ hM] with l h hP
  have hG : LateProfile.halfPeriod J l = (grid J l).period / 2 := by
    change Real.pi * cells J l = 2*Real.pi*(cells J l:ℝ)/2
    ring
  rw [hG] at hP
  refine ⟨h.1,lt_trans ?_ hP⟩
  unfold LateProfile.Primitive.radius
  exact mul_lt_mul_of_pos_right (by linarith) (radius_pos α 30 l)

theorem accumulated (s : Standard Z D M J B t n)
    (hΔ : 1 ≤ radius α 30 l)
    (hr : LateProfile.Primitive.radius (radius α 30 l) (rounds (mass M l)) <
      (grid J l).period / 2)
    (h : ∀ j < rounds (mass M l),
      TrackedRows (Icc (-(q l ^ 2)) 0) (Q := fun i => clockAt (D i))
        (v.row hχ Bhat E₀ E₁ f j))
    (hd : ∀ j ≤ rounds (mass M l), ∀ i, (v.row hχ Bhat E₀ E₁ f j i).Derivatives)
    (k : ℕ) :
    let r := v.row hχ Bhat E₀ E₁ f (rounds (mass M l))
    let start := fun i => (clockAt (D i)).left
    JetContinuous ε (k+1) (fun i =>
      Capped.field (r i).u (start i) - Capped.field (v.u M J i) (start i)) ∧
    JetContinuous ε k (fun i =>
      Capped.field (r i).v (start i) - Capped.field (v.x M J i) (start i)) := by
  intro r start
  let S := v.iteration hχ Bhat E₀ E₁ f
  let r₀ := v.initial hχ Bhat E₀ E₁ f
  have hu := Scheme.sum_trace (Q := fun i => clockAt (D i)) (n := k+1)
    S r₀ w.width hΔ hr (fun j hj i => (s i).cells 14 (j+1) hj)
    (fun j hj => (v.selected_traces hχ Bhat E₀ E₁ f (h j hj) (k+1)).1)
  exact ⟨hu,Scheme.derivative_trace (Q := fun i => clockAt (D i))
    (N := rounds (mass M l)) (n := k) S r₀ w.width (by decide : 0 < 14)
    (hd 0 (Nat.zero_le _)) (hd _ le_rfl) hu⟩

end GsqgSingular.TrialChoice.Responses
