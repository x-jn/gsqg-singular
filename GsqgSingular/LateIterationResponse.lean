/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationPacket
public import GsqgSingular.LateGraphOperator
public import GsqgSingular.LateAnalyticMotionBound
public import GsqgSingular.LateAnalyticN

@[expose] public section

/-!
# Actual nonlinear response on the trial lattice
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
open scoped Real ENNReal Topology
namespace GsqgSingular.LateIteration
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

open Propagator PacketBudget StripTimes
open LateGraph.Moving.Stretch (finiteKernel data)

variable {E α ε H M Q a l : ℝ} {φ χ : ℝ → ℝ} {m b c : ℕ}
  (w : StripProfile α ε φ) (hm : 0 < m)
  (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
  (hχ : GraphKernel.Window χ)

def potential (A : Motion (nextScale l) E) {b c : ℕ}
    (Bhat : C((A.clock α b c).Time,ℝ))
    (E₀ E₁ : Packet α ε m b c A H M → Packet α ε m b c A H M)
    (f : Packet α ε m b c A H M) :=
  LateAnalytic.nonlinear w (LateAnalytic.motion_bound A α b c) (A.stretch α b c)
    (finiteKernel (data w hm hp) hχ (radius α 20 l)) A.shearPath Bhat E₀ E₁ f

end GsqgSingular.LateIteration
