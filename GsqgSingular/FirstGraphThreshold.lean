/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstGraphCarrier
public import GsqgSingular.FirstGraphExponents
public import GsqgSingular.CarrierStripDuty

@[expose] public section

/-!
# One explicit threshold for every admissible first carrier

The lower and upper frequencies are fixed before the lattice is
chosen. The slope constant and the initial-residual constant are
independent of the period and the exterior trial.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.FirstGraph.Scale
open Horizontal Horizontal.VerticalJet Propagator WeightedStep GraphLevel GraphLevel.ErrorMode
open Horizontal.Capped (Grid)

open Filter
open PacketBudget (coefficientData)
open Carrier.Lift (totalCost errorCost)

def Ready {ε : ℝ} (P : KernelData ε 5) (lo U K C : ℝ)
    (q : ℕ) (d : coefficientData) (L : ℝ) : Prop :=
  128 ≤ L ∧
  cost 5 K 1 ≤ L ∧
  (1+U)^5 ≤ L ∧
  (Real.sqrt 2 + ((5:ℝ)+1)) * (1+lo⁻¹)^5 ≤ L ∧
  Series.constant 5 P.cost 8 (1/32) ≤ L ∧
  periodUnit P U ≤ L ∧
  errorCost U 5 C ≤ L ∧
  totalCost U U q d 5 ≤ L ∧
  fullCap lo U q d 5 ≤ L ∧
  slopeThreshold P lo U (cost 5 K 1) q d ≤ L

theorem ready_eventually {ε : ℝ} (P : KernelData ε 5) (lo U K C : ℝ)
    (q : ℕ) (d : coefficientData) : ∀ᶠ L in atTop, Ready P lo U K C q d L := by
  unfold Ready
  exact (eventually_ge_atTop _).and ((eventually_ge_atTop _).and
    ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and
    ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and
    ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and
    ((eventually_ge_atTop _).and (eventually_ge_atTop _)))))))))

end GsqgSingular.FirstGraph.Scale
