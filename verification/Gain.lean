/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialChoiceSharpLimit
public import GsqgSingular.FirstProfileUniformSeeds
public import GsqgSingular.FirstProfileTrialAll

public section

open Filter Set
open scoped Topology

noncomputable section
namespace GsqgSingular.GainTests

open TrialChoice PacketBudget Propagator
set_option maxHeartbeats 2100000
set_option maxRecDepth 7000

/-- A single smooth profile works for the infima at all large scales. -/
theorem rate_one :
    ∃ (R ε : ℝ) (φ : ℝ → ℝ) (w : StripProfile (3/2) ε φ)
      (σ : Band.Scales (3/2-1) R ε),
    have _hprob := w.bump.probability
    ∃ d > 0, ∃ (H : ℕ → ℝ) (b c : ℕ) (D : coefficientData)
      (C₂ C₁ CQ : ℕ → ℕ → ℝ) (C : ℝ) (g : ℝ → ℝ),
      0 < C ∧ leastCurve w σ 3 14 8 b c 3 (1/2) d C H D C₂ C₁ CQ g ∧
      Tendsto g atTop (𝓝 1) := by
  obtain ⟨R,ε,φ,w,σ,d,hd,H,h⟩ :=
    sharp_limit (α := 3/2) (by norm_num) (by norm_num)
  have _hprob := w.bump.probability
  obtain ⟨b,c,D,C₂,C₁,CQ,C,hC,⟨g,hg⟩,hlim⟩ :=
    h 14 8 3 (by norm_num) 3 le_rfl (1/2) (by constructor <;> norm_num)
  refine ⟨R,ε,φ,w,σ,d,hd,H,b,c,D,C₂,C₁,CQ,C,g,hC,hg,?_⟩
  convert hlim g hg using 2
  norm_num

end GsqgSingular.GainTests

#print axioms GsqgSingular.GainTests.rate_one
#print axioms GsqgSingular.TrialChoice.sharp_limit
#print axioms GsqgSingular.TrialChoice.sharp_minimum
#print axioms GsqgSingular.TrialChoice.sharp_bounds
#print axioms GsqgSingular.FirstProfile.first_seeds
#print axioms GsqgSingular.FirstProfile.uniform_seeds
#print axioms GsqgSingular.FirstProfile.trial_all
