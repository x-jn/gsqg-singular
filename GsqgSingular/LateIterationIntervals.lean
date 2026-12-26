/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationClock
public import GsqgSingular.LateIterationResponses

@[expose] public section

/-!
# Nonconstant starting times in each selected cell

A single full interval can be cut at any point strictly before the
last double window. The family is parametrized by the cut itself and
uses one response operator for each of the resulting evolutions.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
open scoped Real ENNReal Topology
namespace GsqgSingular.LateIteration.Example
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

open MeasureTheory StripTimes Propagator TrialChoice
open Band (density)
open TrialChoice.Responses (clockAt)
open PacketBudget (cuts clipped_clock clipped_extension clipped_distinct)

variable {α ε R c₀ d l : ℝ} {φ : ℝ → ℝ}
  {H : ℕ → ℝ} {w : StripProfile α ε φ} {σ : Band.Scales (α-1) R ε}
  [IsProbabilityMeasure (density φ)]

abbrev Starts (A : Motion (nextScale l) (clockPower α)) := cuts (clockAt A)

def restrict (A : Motion (nextScale l) (clockPower α)) (i : Starts A) :
    Motion (nextScale l) (clockPower α) :=
  { A with
    s := i
    law := clipped_clock (P := clockAt A) (l := l) A.law i }

theorem parametric (A : Motion (nextScale l) (clockPower α)) (ha : A.s = -(q l ^ 2)) :
    Motion.Parametric (restrict A) (-(q l ^ 2)) := by
  obtain ⟨_,_,hlam,hB⟩ := A.law.lip
  rw [← ha]
  exact ⟨fun i => i.property.1,clipped_extension (P := clockAt A) hlam.continuousOn,
    clipped_extension (P := clockAt A) hB.continuousOn⟩

theorem distinct (A : Motion (nextScale l) (clockPower α)) :
    ∃ i j : Starts A, (restrict A i).s < (restrict A j).s :=
  clipped_distinct (P := clockAt A) A.law.start

theorem moving_inputs (Z : Program w σ c₀ d H) :
    ∀ᶠ l : ℝ in atTop, ∀ W : Z.Cell l,
      ∃ A : Motion (nextScale l) (clockPower α),
        AffineClock A ∧ (∃ i j : Starts A, (restrict A i).s < (restrict A j).s) ∧
        Nonempty (Responses W (restrict A)) := by
  have hE : 3 ≤ clockPower α := by
    have hp := zero_lt_one.trans w.lower
    unfold clockPower StripTimes.exponent
    exact le_add_of_nonneg_left (by positivity)
  filter_upwards [motion (tunedRange w σ) hE] with l h W
  obtain ⟨A,hf,hc,ha⟩ := h W.l W.freq c₀ Z.rate
  exact ⟨A,ha,distinct A,responses W (restrict A) (fun _ => hf) (fun _ => hc)
    (parametric A ha.1) continuous_subtypeVal⟩

end GsqgSingular.LateIteration.Example
