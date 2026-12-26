/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationSignal
public import GsqgSingular.LateIterationStage
public import GsqgSingular.LateProfileStage
public import GsqgSingular.LateProfilePullback

@[expose] public section

/-!
# The actual last iterate is nonzero

The sign test applies to the graph perturbation itself. Its slow
background enters the evolution, but is subtracted before testing.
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

open LateProfile.Lattice (principal centerSpan AtCenter)
open GraphLevel.Estimates (rescale Bounded)
set_option maxRecDepth 7000
set_option maxHeartbeats 2400000

theorem terminal_sign (Z : Program w σ c₀ d H) (hd : 0 < d) (hM : 0 < M) (hJ : 0 ≤ J) :
    ∀ᶠ l : ℝ in atTop, ∀ {I : Type} [TopologicalSpace I]
      {W : Z.Cell l} {D : I → Motion (nextScale l) (clockPower α)}
      (v : Responses W D) (BH : ∀ i, C(Icc (D i).s (0:ℝ),ℝ))
      (E₀ E₁ : exterior D ε M J) (f : input D ε M J) (i : I) {gain : ℝ},
      let S := v.iteration taper_window BH E₀ E₁ f i
      let r := v.initial taper_window BH E₀ E₁ f i
      let Y := S.run r (rounds (mass M l))
      Controlled S (observation w σ 14) r (ballPower α 14) gain →
      Y.Derivatives →
      ∀ y ∈ Band.I ε, Capped.field Y.v (zeroTime (clockAt (D i))) (0,y) ≤ -(d * start l) := by
  obtain ⟨C,_,h⟩ := selected_price Z w.lower w.upper hM hJ
  filter_upwards [h,terminal_margin hd] with l hprice hm
  intro I _ W D v BH E₀ E₁ f i gain S r Y hball hder
  let P := clockAt (D i)
  let R := v.run i J M id (f i) (BH i) (E₀ i) (E₁ i)
  have hs : id 0 ∈ Icc P.a 0 := right_mem_Icc.mpr P.interval
  have hF : (stretchAt (D i)).lam ⟨id 0,hs⟩ = (D i).f := (D i).law.final
  have hz : Bounded (GraphLevel.Estimates.domain ε) 14 (2^14 * epsilon l ^ 3)
      (rescale 0 0 (D i).f) :=
    LateProfile.bounded_zero (by have : 0 < epsilon l := Real.exp_pos _; positivity)
  have hG := (hprice v i id (f i) (BH i) (E₀ i) (E₁ i)
    (gain := gain) (a := (D i).f) (t := 0) (b := 0) hball hder hs hF hz).1
  have hA : AtCenter ε 14 (centerSpan α l) (nextScale l^(-75:ℝ) * P.r 0 + epsilon l^2)
      (rescale (R.graph 0) 0 (D i).f - principal (D i).f (P.r 0) W.f) :=
    (hG.2.2 (neg_nonpos.mpr P.Spos.le)).2
  have hr : P.r 0 = start l := by
    rw [Moving.r,amplitude,mul_zero,Real.exp_zero,mul_one]
    exact Carrier.Principal.terminal (D i) (energyOrder α) (jetOrder α) α
  rw [hr] at hA
  have hp := (Z.wave_data W le_rfl le_rfl).2.2
  intro y hy
  rw [← terminal_value hder (by decide : 0 < 14) (D i).f hy]
  exact terminal_center (D i).positive hm hp hA y hy

end GsqgSingular.TrialChoice.Responses
