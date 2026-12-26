/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationSpace

@[expose] public section

/-!
# Cutoff multiplication on a varying clock
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
open scoped Real ENNReal Topology
namespace GsqgSingular.LateIteration
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

variable {P : Moving} {G : Grid} {K Δ : ℝ} {E : Set ℝ} [CompactSpace E] {m : ℕ}

def window (hK : 0 ≤ K) (Δ : ℝ) (i : ℕ) (u : P.Paths G K E m) :=
  (P.admissible hK).mask G E m (etaCoeff G Δ i) u

end GsqgSingular.LateIteration
