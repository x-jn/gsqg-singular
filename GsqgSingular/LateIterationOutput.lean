/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationResponses
public import GsqgSingular.LateIterationTrace

@[expose] public section

/-!
# Traces of the selected corrections along the actual iteration

The selected functions, the time rate and every fixed initial jet
vary continuously. All three assertions use the very same source.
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
  {j : ℕ} (h : TrackedRows (Icc (-(q l ^ 2)) 0) (Q := fun i => clockAt (D i))
    (v.row hχ Bhat E₀ E₁ f j))

include h

theorem selected_paths :
    let S := v.iteration hχ Bhat E₀ E₁ f
    let g := fun i => (v.row hχ Bhat E₀ E₁ f j i).f
    let I₀ := Icc (-(q l ^ 2)) 0
    let P := fun i => clockAt (D i)
    Tracked I₀ (Q := P) (fun i => (S i).V (g i)) ∧
    Tracked I₀ (Q := P) (fun i => (S i).X (g i)) ∧
    Tracked I₀ (Q := P) (fun i => (S i).rhs (g i)) :=
  Motion.Solver.pick_tracked v.solver (by decide : 0 < 14) Z.profile (cap_nonneg M l)
    v.params v.same_freq v.same_rate v.starts
    (N := fun i => (v.row hχ Bhat E₀ E₁ f j i).f) h.2.2.2

theorem selected_traces (n : ℕ) :
    let S := v.iteration hχ Bhat E₀ E₁ f
    let g := fun i => (v.row hχ Bhat E₀ E₁ f j i).f
    JetContinuous ε n (fun i => Capped.field ((S i).V (g i)) (clockAt (D i)).left) ∧
    JetContinuous ε n (fun i => Capped.field ((S i).X (g i)) (clockAt (D i)).left) :=
  Motion.Solver.jets_at_start v.solver (by decide : 0 < 14) Z.profile (cap_nonneg M l)
    v.params v.same_freq v.same_rate v.starts
    (N := fun i => (v.row hχ Bhat E₀ E₁ f j i).f) h.2.2.2 n

end GsqgSingular.TrialChoice.Responses
