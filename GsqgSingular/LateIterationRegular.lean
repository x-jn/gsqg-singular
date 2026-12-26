/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationStage
public import GsqgSingular.LateIterationPaths
public import GsqgSingular.LateIterationDynamics

@[expose] public section

/-!
# Propagation of continuity and symmetry for the actual trial

The exterior source is sampled only at inputs for which the previously
proved closed-ball estimate and reflection both hold.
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

variable {B : ℕ → ℝ} {t : ℝ} {n : ℕ}

set_option maxHeartbeats 2200000 in
theorem Stage.regular {hχ : GraphKernel.Window χ} (hs : Stage Z hχ M J B t n l) :
    ∀ {I : Type} [TopologicalSpace I] {W : Z.Cell l}
      {D : I → Motion (nextScale l) (clockPower α)} (v : Responses W D),
    ∀ (Bhat : ∀ i, C(Icc (D i).s (0:ℝ),ℝ))
      (E₀ E₁ : exterior D ε M J) (f : input D ε M J),
    (∀ i, ‖(D i).shearPath - Bhat i‖ ≤ epsilon l ^ 2) →
    (∀ i, ‖YoungStrip.Late.plain (clockAt (D i)).W ε M J l 14 (f i)‖ ≤ epsilon l ^ 2) →
    (∀ i, PreparedYoung.Strong (clockAt (D i)) (stretchAt (D i))
      (14 + 1 : ℝ) (fun _ => epsilon l ^ 3) (f i)) →
    (∀ i, PreparedOld.Late.Control (clockAt (D i)) ε M J l 14 (E₀ i)) →
    Tail w σ D M J E₁ →
    PreparedOld.Late.ContinuousFamily (Icc (-(q l ^ 2)) 0) (fun i => clockAt (D i))
      ε M J l 14 E₀ →
    YoungStrip.Late.Preserves (fun i => clockAt (D i)) ε M J l 14 E₁ →
    LateAnalytic.RealTracked (P' := fun i => clockAt (D i)) (Icc (-(q l ^ 2)) 0) Bhat →
    (∀ i, Parity (-1) (f i)) →
    Tracked (Icc (-(q l ^ 2)) 0) (Q := fun i => clockAt (D i)) f →
    ∀ j ≤ rounds (mass M l),
      TrackedRows (Icc (-(q l ^ 2)) 0) (Q := fun i => clockAt (D i))
        (v.row hχ Bhat E₀ E₁ f j) ∧
      ∀ i, (v.row hχ Bhat E₀ E₁ f j i).Reflects ∧
        (v.row hχ Bhat E₀ E₁ f j i).Derivatives ∧
        LateAnalytic.Safe (stretchAt (D i)) (f i + (v.row hχ Bhat E₀ E₁ f j i).v) := by
  intro I _ W D v Bhat E₀ E₁ f hb hf hstrong h₀ h₁ h₀' h₁' hB ho ht
  obtain ⟨std,hj,hf₁,hx,hball⟩ := hs v Bhat E₀ E₁ f hb hf hstrong h₀ h₁
  obtain ⟨hu,hv,hd⟩ := v.initial_tracked std
  have hinit := v.initial_regular std
  exact Motion.Solver.dynamics v.solver (by decide : 0 < 14) Z.profile hχ
    (Bhat := Bhat) (u := v.u M J) (v := v.x M J) (d := v.velocity M J)
    (gain := chargeFactor Z M B l) v.params v.same_freq v.same_rate v.starts
    std hj h₀ h₀' h₁' hB hf₁ hx ho (fun i => (hinit i).1) (fun i => (hinit i).2.1)
    (fun i => (hinit i).2.2) ht hu hv hd hball

end GsqgSingular.TrialChoice.Responses
