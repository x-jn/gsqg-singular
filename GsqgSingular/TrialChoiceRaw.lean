/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialChoiceReserve
public import GsqgSingular.MovingProfileRaw
public import GsqgSingular.MovingProfileSchedule

@[expose] public section

/-! # Numerical orders and quantifiers for the late graph -/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.TrialChoice

open Scales FrameChain
open FirstProfile (bottom threshold bottom_pos interval)
open StripTimes (exponent)
open MovingProfile (Raw Schedule ScheduleAll)
open PV.Convolution.Growth (Gevrey)

variable {α e R κ K : ℝ} {φ : ℝ → ℝ}

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

/-- All slow and old exterior inputs in Raw are the actual ones.
The exponent for the kth joining derivative is chosen independently
of the later change of cutoff in the old-field projection. -/
def late (ha : 1 < α) (hu : α < 2) (s : Band.Scales (α-1) R e)
    (h : Band.Bump e φ) (κ K : ℝ) :=
  ∀ (c C τ C' : ℝ) (hc : 0 < c), c ≤ 1 → ∀ hC : 1 ≤ C, 0 < τ → τ ≤ 1 → C ≤ C' →
    ∃ A : ℕ → ℝ, (∀ k, exponent α ≤ A k) ∧
      Raw (fixedParams ha hu s h hc hC A) c C' τ e κ K φ 8 (slowProfile ha hu s h) A

def lateChoice (ha : 1 < α) (hu : α < 2) (s : Band.Scales (α-1) R e)
    (h : Band.Bump e φ) :=
  ∀ κ₁ : ℝ, 0 < κ₁ → ∃ κ K : ℝ, 0 < κ ∧ κ ≤ κ₁ ∧ 0 ≤ K ∧ late ha hu s h κ K

end GsqgSingular.TrialChoice
