/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialChoiceRealize
public import GsqgSingular.CausalObservedBand

@[expose] public section

/-! # Observation of the same selected histories -/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.TrialChoice

open Causal.Observed.Diagonal
open PV.Convolution.Growth (Gevrey)
variable {α e R : ℝ} {φ : ℝ → ℝ}

set_option maxRecDepth 7000
set_option maxHeartbeats 2600000

/-- The initial frequency, trial motions and limit are compatible with
all the observations at the centre. -/
theorem lateChoice.observed {ha : 1 < α} {hu : α < 2}
    {s : Band.Scales (α-1) R e} {h : Band.Bump e φ}
    (hz : lateChoice ha hu s h) (hg : Gevrey univ φ) :
    ∀ᶠ b : ℝ in atTop, Selected α b := by
  obtain ⟨d,D,κ,M,hd,hκ,hD,hs,hn⟩ := compatible ha hu s h (fun M _ =>
    MovingProfile.moving_of_schedule ha hu s h hz.schedule M)
  exact from_band ha hu hd h s hg hκ hD hs hn

end GsqgSingular.TrialChoice
