/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialBarrier
public import GsqgSingular.FrameGrowth

@[expose] public section

/-!
# Uniform indexing of the observation frame

At zero the previous frame is the constant identity frame. At a
successor the relative coordinates use the previous dynamic stage.
-/

noncomputable section
open Set
namespace GsqgSingular.BareTangent

open Scales LayerScale FrameChain
open MovingFrame (Frame)
open TrialUpdate (axis)

variable {b first : ℝ}

def previousStage (y : ℕ → Stage b) : ℕ → Stage b
  | 0 => ⟨0,FirstStretch.trivialFrame (T b),fun _ => 0⟩
  | i+1 => y i

def previousWidth (b first : ℝ) : ℕ → ℝ
  | 0 => first
  | i+1 => w b i

theorem previous_pos (hf : 0 < first) (b : ℝ) (i : ℕ) :
    0 < previousWidth b first i := by
  cases i with
  | zero => exact hf
  | succ j => exact w_pos b j

theorem previous_delta (first : ℝ) (y : ℕ → Stage b) (i : ℕ) (t : ℝ) :
    (previousStage y i).F.δ (previousWidth b first i) t =
      width b first (lengths y) i t := by
  cases i with
  | zero => exact div_one first
  | succ _ => rfl

theorem previous_axis (y : ℕ → Stage b) (i : ℕ) (t : ℝ) :
    (previousStage y i).F.e t = axis y i t := by
  cases i <;> rfl

end GsqgSingular.BareTangent
