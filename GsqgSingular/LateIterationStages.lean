/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationStage
public import GsqgSingular.LateStart

@[expose] public section

/-!
# Uniform choice of the finite iteration

The cutoff constants are fixed after the carrier and before any of the moving inputs.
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

theorem stages (Z : Program w σ c₀ d H) (hχ : GraphKernel.Window χ)
    (hM : 0 < M) (hJ : 0 ≤ J) :
    ∃ (B : ℕ → ℝ) (t : ℝ) (n : ℕ), (∀ i, 0 < B i) ∧ 0 < t ∧
    ∀ᶠ l : ℝ in atTop, Stage Z hχ M J B t n l := by
  obtain ⟨B,t,n,hB,ht,hs⟩ := stage Z hχ hM hJ
  have hE : 0 < clockPower α := by
    have hα := zero_lt_one.trans w.lower
    unfold clockPower StripTimes.exponent
    positivity
  have hi : ∀ᶠ l : ℝ in atTop, Start Z hχ M J l :=
    LateStart.pk_initial.{0} w (by decide : 0 < 14) Z.profile hχ σ (tunedRange w σ)
      (energyOrder α) (jetOrder α) (waveCost α) (H 15) hE hJ hM Z.rate.1 Z.nonneg
  refine ⟨B,t,n,hB,ht,?_⟩
  filter_upwards [hs,hi] with l h h₀
  exact h h₀

end GsqgSingular.TrialChoice.Responses
