/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphMotion
public import GsqgSingular.LateGraphCost
public import GsqgSingular.PacketBudgetGeometry

@[expose] public section

/-!
# The physical grid and capped frequency paths
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
open scoped Real ENNReal Topology
namespace GsqgSingular.LateIteration
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

open StripTimes PacketBudget
variable {l E : ℝ}

abbrev Packet (α ε : ℝ) (m b c : ℕ) (D : Motion (nextScale l) E) (H M : ℝ) :=
  (D.clock α b c).Paths (grid H l) (cap M l) (domain ε) m

end GsqgSingular.LateIteration
