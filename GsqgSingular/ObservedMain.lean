/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.Main
public import GsqgSingular.ObservedSelection

@[expose] public section

/-! # The actual sequence of centre observations -/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.MainTheorems

open Causal.Observed.Diagonal
open TrialChoice (profile of_lattice lattice_estimates)
open Propagator (StripProfile)

variable {α P : ℝ}

set_option maxRecDepth 9000
set_option maxHeartbeats 3600000

theorem observed (ha : 1 < α) (hu : α < 2) :
    ∀ᶠ b : ℝ in atTop, Selected α b := by
  obtain ⟨R,e,φ,σ,h,hg⟩ := profile ha hu
  let w : StripProfile α e φ := ⟨ha,hu,h,σ.pos,σ.thin⟩
  have _hprob := h.probability
  exact (of_lattice w σ (lattice_estimates w σ)).observed hg

theorem joint (ha : 1 < α) (hu : α < 2) :
    ∀ᶠ b : ℝ in atTop, Joint α b :=
  (observed ha hu).mono fun _ h => h.joint ha hu.le

theorem tangent (ha : 1 < α) (hu : α < 2) :
    ∀ᶠ b : ℝ in atTop, ∀ P : ℝ, 0 < P → AtTime α b P :=
  (joint ha hu).mono fun _ h _ hp => h.prescribed hp

end GsqgSingular.MainTheorems
