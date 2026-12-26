/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialChoiceWaves
public import GsqgSingular.CarrierStripTransfer

@[expose] public section

/-!
# The selected wave on an actual schedule

The coefficient table and vertical wave do not vary with the motion.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
open scoped Real ENNReal Topology
namespace GsqgSingular.TrialChoice.Frozen
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph


open MeasureTheory Propagator Carrier
open Band (density)
open PacketBudget (coefficientData)

variable {α ε R L E B ρ c₀ d C : ℝ} {φ : ℝ → ℝ} {M m p b c : ℕ}
  {H : ℕ → ℝ} {D : coefficientData} {C₂ C₁ CQ : ℕ → ℕ → ℝ}
  [IsProbabilityMeasure (density φ)]
  {w : StripProfile α ε φ} {σ : Band.Scales (α-1) R ε}
  (W : Frozen w σ p M m b c E B ρ c₀ d C H D C₂ C₁ CQ L)

theorem on_motion (A : Motion L E) (hf : A.f = W.l) :
    Region α ε A.f φ ∧
    Resolves α ε A.f (L^(-40:ℝ)) φ ∧
    Band.SmoothWave ε φ (α-1) A.f (L^(-40:ℝ)) W.f ∧
    Solution α ε A.f (L^(-40:ℝ)) φ W.f p W.Z ∧
    Carrier.Lift.Entries p ε (L^(-40:ℝ)) W.Z D := by
  rw [hf]
  obtain ⟨hr,_,_,_,_,_,hw,_,hres,hsol,hs,_⟩ := W.wave
  exact ⟨hr,hres,hw,hsol,hs⟩

end GsqgSingular.TrialChoice.Frozen
