/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.StripLimitMain
public import GsqgSingular.RecoveryEnergyNesting
public import GsqgSingular.RecoveryEnergyRectangles

@[expose] public section

/-! # Identity of the layers used in the off-centre estimates -/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.OffCenter

open MeasureTheory Metric SmoothLimit SmoothStability
open Scales LayerScale FrameChain TrialUpdate
open FiniteHistory (datum strip caps physical)
open StripLimit (Expansion InitialJets)
open scoped ContDiff ENNReal Topology
variable {α b first c C c' C' S r t : ℝ} {W : ℕ → Schauder.Window}
  {q : StripLimit.Profile} {g : LayerScale.Rows} {a : StripLimit.Amplitude}
  {θ : ℕ → Path} {u : ℕ → Velocity}
  {f : ℕ → Smooth} {i j k n m : ℕ}

set_option maxHeartbeats 2000000
set_option maxRecDepth 7500

/-- Preserve the actual passive profiles, their clock and the gap to
younger supports at the same finite fixed points. -/
def Recovered (x : ℕ → Trials W α b first c C)
    (q : StripLimit.Profile) (u : ℕ → Velocity) (g : LayerScale.Rows) : Prop :=
  ∃ (ha : 1 < α) (hu : α < 2) (B : ℕ → ℝ) (Y : ℕ → ℕ → Stage b),
    first ≤ 1 ∧ caps b first W ∧
    (∀ i, Q b (i+1) + 1/4 ≤ GlobalEnergy.testRadius α b i) ∧
    g = (fun n => lengths (Y n)) ∧
    q = (fun n => strip ha hu.le (B n) (T_pos b) n (x n)) ∧
    u = (fun n => Clock.physicalVelocity ha hu.le (B n) (datum n (x n))) ∧
    (∀ n, physical ha hu n (B n) (x n) (T b)) ∧
    (∀ n, RecoveryEnergy.Nested ha hu (B n) (T b) n (x n) (Y n)) ∧
    ∀ n, RecoveryEnergy.Plateaus ha hu (B n) (T b) n (x n) (Y n)

end GsqgSingular.OffCenter
