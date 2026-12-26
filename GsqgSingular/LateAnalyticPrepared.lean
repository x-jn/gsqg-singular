/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateAnalyticExterior
public import GsqgSingular.LateAnalyticFirst
public import GsqgSingular.LateAnalyticHolomorphic

@[expose] public section

/-!
# Analyticity and exact increments with both prepared exterior maps
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set
open scoped ENNReal

namespace GsqgSingular.LateAnalytic
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph
open LateGraph.Moving.Stretch
open PreparedYoung (packetGrid)
open PacketBudget (radius)

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {P : X → Moving} {ε C H l α C₀ ν β T D : ℝ} {m : ℕ} {φ : ℝ → ℝ}
    {R : ∀ x, (P x).Time → PreparedOld.Input α C₀ l}
    {L U : ∀ x, (P x).Time → ℝ}
    {E₀ : ∀ x, Packet (P x) ε C H l m → Packet (P x) ε C H l m}
    (w : Propagator.StripProfile α ε φ)
    (h₀ : PreparedOld.Late.Prepared P ε C H l m R L U E₀)
    (x : X) {a : Z → GsqgSingular.Path} {τ : Z → (P x).Time → Icc 0 T}
    {Λ V : Z → (P x).Time → ℝ} {g : Z → Packet (P x) ε C H l m → Packet (P x) ε C H l m}
    (h₁ : YoungStrip.Late.MovingEstimates (P x) ε α C H l D m a τ Λ V g)
    (z : Z) (hr : (P x).r₀ ≤ 1) {S : Moving.Stretch (P x)}
    {f v : Packet (P x) ε C H l m} (B Bhat : C((P x).Time,ℝ))

include h₀ h₁

theorem prepared_analytic (A : KernelData ε m) (hs : Safe S (f+v)) :
    AnalyticAt ℂ (nonlinear w hr S A B Bhat (E₀ x) (g z) f) v :=
  nonlinear_analytic w hr S A B Bhat hs.small
    (((h₀.2 x).2.2 _ hs.2).1) ((h₁.1 z _ hs.2).1)

theorem prepared_increment (s : (P x).Time)
    (hf : Safe S f) (hs : Safe S (f+v)) (hf' : Capped.Hermitian f) (hv' : Capped.Hermitian v)
    (hL : 0 < L x s) (hl : Λ z s = L x s) (hu : ν * U x s = 1)
    (hv : ν * V z s = 1) (hb : β = ν * Bhat s)
    (ξ : ℝ) (y : domain ε) :
    let Ψ := PreparedOld.stream C H (L x s) (R x s)
    let Φ := YoungStrip.Late.repeated (packetGrid H l) (L x s)
      (PreparedYoung.potential α (radius α 20 l) (a z (τ z s)))
    let Y := y.val + sample f s ξ y
    let Y' := y.val + sample (f+v) s ξ y;
    -(β/2)*Y'^2 + (Ψ + Φ) (ξ / L x s,Y') - (-(β/2)*Y^2 + Ψ (ξ / L x s,Y)) =
      ν * sample (increment w hr Bhat (E₀ x) (g z) f v) s ξ y := by
  have hs' : Capped.Hermitian (f+v) := by
    intro i t y
    simp only [coeff_add,add_apply,value_add,Pi.add_apply,hf' i t y,
      hv' i t y,map_add]
  exact increment_exact w hr Bhat hf' hv' hb
    (prepared_exterior (h₀.2 x).2.1 h₁ z hf hs hf' hs' hL hl hu hv) ξ y

end GsqgSingular.LateAnalytic
