/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialChoiceRealize
public import GsqgSingular.TrialChoiceStage

@[expose] public section

/-! # Finite maximal lifetimes on the singular side of SQG -/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.MainTheorems

open Propagator (StripProfile)
open TrialChoice (profile of_lattice lattice_estimates)

variable {α T : ℝ}

set_option maxRecDepth 9000
set_option maxHeartbeats 3600000 in
theorem selection (ha : 1 < α) (hu : α < 2) :
    (∃ t, StripLimit.SymmetricSingularity α t) ∧
    (∀ T : ℝ, 0 < T → WitnessAt α T) ∧ AtExponent α := by
  obtain ⟨R,e,φ,σ,h,hg⟩ := profile ha hu
  let w : StripProfile α e φ := ⟨ha,hu,h,σ.pos,σ.thin⟩
  have hprob := h.probability
  exact (of_lattice w σ (lattice_estimates w σ)).solution hg

end GsqgSingular.MainTheorems

namespace GsqgSingular

theorem witnesses (α : ℝ) (ha : 1 < α) (hu : α < 2) (T : ℝ) (hp : 0 < T) :
    WitnessAt α T :=
  (MainTheorems.selection ha hu).2.1 T hp

theorem prescribed : PrescribedStatement :=
  fun α ha hu T hp => (witnesses α ha hu T hp).blowup

theorem main : MainStatement := fun _ ha hu => (MainTheorems.selection ha hu).2.2

theorem three_halves : AtExponent (3/2) := main _ (by norm_num) (by norm_num)

theorem first_exponent : FirstExponent := ⟨3/2,by norm_num,by norm_num,three_halves⟩

end GsqgSingular
