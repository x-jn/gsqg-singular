/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphEnergy
public import GsqgSingular.WeightedStepEmbed

@[expose] public section

/-!
# The physical Hilbert component of the moving norm
-/

noncomputable section
open Real
namespace GsqgSingular.LateGraph
open Horizontal VerticalJet Propagator Hyperplane
open Band (density Scales)
open WeightedStep (sqrt_energyMap energyMap_bound)

variable {α ε R : ℝ} {φ : ℝ → ℝ} (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)

def observation (m : ℕ) : Observation (domain ε) m (FullGraph (density φ)) where
  embed := w.embed m
  bound u := by
    rw [← sqrt_energyMap w σ]
    exact mul_le_mul_of_nonneg_left (energyMap_bound w σ u) (Real.sqrt_nonneg _)

theorem observation_norm {m : ℕ} (u : Jet (domain ε) m) :
    ‖(observation w σ m).embed u‖ = GraphKernel.tau (signedProfile φ) (value 0 u) :=
  w.embed_norm u

end GsqgSingular.LateGraph
