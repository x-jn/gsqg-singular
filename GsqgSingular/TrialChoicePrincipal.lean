/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialChoiceProgram
public import GsqgSingular.CarrierPrincipalParametric

@[expose] public section

/-! # The selected paths for all right hand sides and all observations -/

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

/-- One lift of the principal trajectory, with its rate and the solver
using the common hyperplanes of the cell. -/
structure Responses (W : Z.Cell l) (D : I → Motion (nextScale l) (clockPower α)) where
  freq : ∀ i, (D i).f = W.l
  rate_eq : ∀ i, (D i).c₀ = c₀
  params : Motion.Parametric D (-(q l ^ 2))
  starts : Continuous (fun i => (D i).s)
  F : ∀ i, WeightedStep.Family ε 14 (D i).s
  solver : ∀ i, (D i).Solver w σ 14 (energyOrder α) (jetOrder α) Z.C W.proj W.dir (F i)
  X : I → ℝ → FullGraph (density φ)
  U : ∀ i, C(Icc (D i).s (0:ℝ), Jet (domain ε) 15)
  path : ∀ i,
    let A := D i
    A.schedule.GraphPrincipal σ w.bump.profile zero_le_one
      (principalProjection W.x W.y) (modeTerminal W.x W.y)
      (graphMap σ w.bump.profile (W.z • growing W.x W.y)) (((nextScale l)^78)⁻¹) (X i)
  lifts : ∀ i t, w.embed 15 (U i t) = X i t
  reflect : ∀ i t, ∀ y ∈ domain ε, value 0 (U i t) (-y) = -conj (value 0 (U i t) y)
  derivative : ∀ i t, ∀ y ∈ domain ε,
    value 0 (rate w (D i).scalePath (D i).shearPath (U i) t) (-y) =
      -conj (value 0 (rate w (D i).scalePath (D i).shearPath (U i) t) y)
  bounds : ∀ i,
    let A := D i
    let P := A.clock α (energyOrder α) (jetOrder α)
    InTime P (waveCost α) W.u (U i) ∧
      P.TimeDeriv (U i) (rate w A.scalePath A.shearPath (U i))
  uniform :
    let J := Icc (-(q l ^ 2)) (0:ℝ)
    let P := fun i => (D i).clock α (energyOrder α) (jetOrder α)
    Continuous (fun i => (U i).comp (clamp J (P i)))
  tracked : ∀ (G : Grid) (K : ℝ),
    let J := Icc (-(q l ^ 2)) (0:ℝ)
    let P := fun i => (D i).clock α (energyOrder α) (jetOrder α)
    let V := fun i => rate w (D i).scalePath (D i).shearPath (U i)
    Tracked J (Q := P) (fun i => ell G (ENNReal.ofReal K) (P i).W w.width w.thin (U i)) ∧
    Tracked J (Q := P) (fun i => primitive G (ENNReal.ofReal K) (P i).W w.width w.thin (U i)) ∧
    Tracked J (Q := P) (fun i => primitive G (ENNReal.ofReal K) (P i).W w.width w.thin (V i))

theorem responses (W : Z.Cell l) (D : I → Motion (nextScale l) (clockPower α))
    (hf : ∀ i, (D i).f = W.l) (hc : ∀ i, (D i).c₀ = c₀)
    (hD : Motion.Parametric D (-(q l ^ 2))) (hs : Continuous (fun i => (D i).s)) :
    Nonempty (Responses W D) := by
  classical
  choose F hF using fun i => W.solvers (D i) (hf i)
  obtain ⟨X,U,hX,hU⟩ := Carrier.Principal.parametric w σ (D := D)
    W.large W.tuned W.unit W.mode W.principal hf hc hD hs
  have h := hU (energyOrder α) (jetOrder α)
  refine ⟨⟨hf,hc,hD,hs,F,hF,X,U,fun i => (hX i).1,fun i => (hX i).2.2.1,
    fun i => (hX i).2.2.2.1,fun i => (hX i).2.2.2.2.1,?_,
    (h (grid 0 l) 0).1,fun G K => (h G K).2⟩⟩
  exact fun i => (hX i).2.2.2.2.2.2 _ _

theorem Responses.same_freq (v : Responses W D) (i j : I) :
    (D i).f = (D j).f := (v.freq i).trans (v.freq j).symm

theorem Responses.same_rate (v : Responses W D) (i j : I) :
    (D i).c₀ = (D j).c₀ := (v.rate_eq i).trans (v.rate_eq j).symm

end GsqgSingular.TrialChoice
