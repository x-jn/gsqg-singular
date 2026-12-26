/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialChoiceFinish
public import GsqgSingular.LateIterationStages
public import GsqgSingular.MovingProfileMaterials

@[expose] public section

/-! # The simultaneous late selection for every trial family -/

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

open TrialUpdate (packetRate packetRate_bounds)
open PacketBudget (taper_window)
open MovingProfile (LatticeRows)

set_option maxHeartbeats 3200000 in
theorem lattice_estimates (w : StripProfile α ε φ) (σ : Band.Scales (α-1) R ε) :
    latticeGoal w σ := by
  intro d κ K J _hk hd _hK hK' c U U' τ hc _hc' hU ht ht' _hU' Z
  let a := fixedParams w.lower w.upper σ w.bump hc hU Z.A
  have hr : a.c ≤ 1 := (packetRate_bounds (zero_lt_one.trans w.lower) hc).2.1
  obtain ⟨B,t,n,_,_,hF⟩ := Responses.stages Z taper_window
    (zero_lt_one.trans_le a.mass) (zero_le_one.trans a.strain)
  have hm := MovingProfile.material a w σ Z hc ht ht' hr rfl hd hK' U' B t n
  exact material.lattice_rows hc ht ht' hr rfl rfl rfl hF hm

end GsqgSingular.TrialChoice
