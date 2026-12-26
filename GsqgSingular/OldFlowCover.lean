/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowHistory
public import GsqgSingular.OldFlowTube
public import GsqgSingular.OldFlowSegment
public import GsqgSingular.BareTangentPrevious

@[expose] public section

/-!
# The unindexed support and growth estimates used by the bare flow
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real Filter MovingFrame Scales FrameChain
open TrialUpdate (Trials)
open BareTangent (previousStage previousWidth)
open Causal.Observed (speed)
open OldField (rowVelocity)
set_option maxRecDepth 4096

variable {α b first B c C S : ℝ} {ha : 1 < α} {hu : α < 2}
    {n i : ℕ} {Ω : ℕ → Schauder.Window} {z : Trials Ω α b first c C}
    {y : ℕ → Stage b}

def Covered (ha : 1 < α) (hu : α < 2) (B S : ℝ) (n : ℕ)
    (z : Trials Ω α b first c C) (y : ℕ → Stage b) (i : ℕ) : Prop :=
  let F := (previousStage y i).F
  let v := previousWidth b first i
  ∃ a : ℝ, Confines ha hu B S n z y i F v a ∧
    CommonGrowth (samples (rowVelocity ha hu B n z y i)
      (speed ha hu.le B (T_pos b) n z i) (narrow F v (L b i) (L b i ^ 6)))
      (y i).F.g 0 S (Q b (i+1)^5)

end GsqgSingular.OldFlow
end
