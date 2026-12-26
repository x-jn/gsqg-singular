/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.ObservedMain
public import GsqgSingular.ObservedRates

@[expose] public section

/-! # One solution with all the prescribed centre observations -/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.MainTheorems

open Causal.Observed.Diagonal

variable {α T : ℝ}

theorem histories (ha : 1 < α) (hu : α < 2) :
    ∀ᶠ b : ℝ in atTop, Result α b :=
  (observed ha hu).mono fun _ h => h.result ha hu

theorem at_time (ha : 1 < α) (hu : α < 2) :
    ∀ᶠ b : ℝ in atTop, ∀ T : ℝ, 0 < T →
      ∃ f θ u z M A B, History α b T f θ u z M A B :=
  (histories ha hu).mono fun _ h _ hp => h.at_time hp

end GsqgSingular.MainTheorems

namespace GsqgSingular

theorem point_breakdown (α : ℝ) (ha : 1 < α) (hu : α < 2) (T : ℝ) (hp : 0 < T) :
    PointBreakdownAt α T := by
  obtain ⟨b,hb⟩ := (MainTheorems.histories ha hu).exists
  exact hb.point_breakdown hp

end GsqgSingular
