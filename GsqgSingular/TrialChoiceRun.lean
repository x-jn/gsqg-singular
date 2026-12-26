/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialChoicePrincipal
public import GsqgSingular.LateIterationFrozen
public import GsqgSingular.MovingProfileRun
public import GsqgSingular.PacketBudgetCarrierMoving
public import GsqgSingular.EarlyEnergyLift

@[expose] public section

/-! # A single run with a realized principal trace -/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.TrialChoice

open MeasureTheory Horizontal.VerticalJet
open LateGraph Propagator Hyperplane
open StripProfile (waveDegree)
open Band (density JetBound SmoothWave)
open PacketBudget (coefficientData ballPower)
open StripTimes (exponent nextScale)
open EarlyEnergy.Stream.Joining (Table)

set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

variable {α ε R L c₀ d C κ K : ℝ} {φ : ℝ → ℝ}
    {H : ℕ → ℝ} {w : StripProfile α ε φ} {σ : Band.Scales (α-1) R ε}
    [IsProbabilityMeasure (density φ)]

open Horizontal Horizontal.Capped
open LateIteration WeightedStep
open Carrier.Principal (InTime rate ell primitive down)
open scoped ComplexConjugate RealInnerProductSpace ENNReal
open FirstScale (duration)
open StripTimes (q)

variable {l : ℝ} {I : Type} [TopologicalSpace I] {Z : Program w σ c₀ d H}
    {W : Z.Cell l} {D : I → Motion (nextScale l) (clockPower α)}

open EarlyEnergy.Stream.Joining (Run Leading)
open PacketBudget (cap taper_window)

namespace Responses

variable (v : Responses W D) (i : I) (B M : ℝ)

include v in
theorem interval : (D i).f ∈ Icc (tunedRange w σ).lo (tunedRange w σ).hi := by
  rw [v.freq]
  exact W.freq

include v in
theorem tuning : Tuned (density φ) (α-1) R (scaleMu (nextScale l)) (D i).f := by
  rw [v.freq]
  exact W.tuned

abbrev Column (α ε : ℝ) {l : ℝ} (A : Motion (nextScale l) (clockPower α)) (B M : ℝ) :=
  Packet α ε 14 (energyOrder α) (jetOrder α) A B M

variable (clock : ℝ → ℝ) (f : Column α ε (D i) B M)
    (Bhat : C(((D i).clock α (energyOrder α) (jetOrder α)).Time,ℝ))
    (E₀ E₁ : Column α ε (D i) B M → Column α ε (D i) B M)

def run : Run α ε M B l ((D i).clock α (energyOrder α) (jetOrder α)) 14
    (truncation α) :=
  MovingProfile.run (D i) (v.solver i) (by decide) Z.profile taper_window B M clock
    f Bhat E₀ E₁ (W.on_motion _ (v.freq i)).2.2.2.1 (W.on_motion _ (v.freq i)).1 (v.U i)

theorem leading :
    Leading w σ 14 (energyOrder α) (jetOrder α) 15 (waveCost α)
      (D i) B M (v.run i B M clock f Bhat E₀ E₁).base :=
  Leading.of_frozen W (D i) (v.freq i) (v.path i) (v.lifts i) (v.bounds i).1
    (by decide) B M

theorem tail :
    let s := v.run i B M clock f Bhat E₀ E₁
    let P := (D i).clock α (energyOrder α) (jetOrder α)
    ∀ j ∈ Finset.Icc 2 (truncation α), ∀ x, ∀ y : domain ε,
      YoungStrip.eval (grid B l) (ENNReal.ofReal (cap M l)) P.W 14 x P.left y (s.tail j) =
        (P.r P.a : ℂ)^j * Carrier.synth s.coeff j x y :=
  EarlyEnergy.Stream.Joining.lift ((D i).clock α (energyOrder α) (jetOrder α)) (grid B l)
    (cap M l) 14 (truncation α) ((W.on_motion _ (v.freq i)).2.2.2.1.prim_regular
      (W.on_motion _ (v.freq i)).1)

end Responses
end GsqgSingular.TrialChoice
