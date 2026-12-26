/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphResult

@[expose] public section

/-!
# One physical graph at every admissible order

The solution at a low order is held fixed. Increasing the required order
only changes the scale threshold and the Banach representative used to
estimate this same path.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1150000
open Set Filter
open scoped ENNReal ContDiff Topology
namespace GsqgSingular.SlowGraph
open Causal StripTimes

variable {α ε T l A B H lo hi R R' : ℝ} {m n a a' : ℕ}
    {P : Profile α ε m} {P' : Profile α ε n}

def Profile.atOrder (P : Profile α ε m) {n : ℕ} (hn : 0 < n) : Profile α ε n :=
  ⟨P.φ,P.ρ,P.bump,P.even,P.measurable,P.bound,P.plateau,P.lower,P.upper,
    P.positive,P.small,hn⟩

namespace Prepared

variable (h : Prepared P A H B lo hi R a l) (h' : Prepared P' A H B lo hi R' a' l)
    (S : Strip T H l) (hlo : lo ≤ S.f) (hhi : S.f ≤ hi)
    (X : C(Time T, PreparedOld.Input α B l))

theorem agree_le (hn : n ≤ m) (hφ : P.φ = P'.φ) (hρ : P.ρ = P'.ρ) :
    Clock.graphPath (h.solution S hlo hhi X) = Clock.graphPath (h'.solution S hlo hhi X) := by
  have he := h.same_order S hlo hhi X h' hn hφ hρ
  exact (Clock.restrict_graphPath hn (h.solution S hlo hhi X)).symm.trans
    (congrArg Clock.graphPath he)


theorem agree (hφ : P.φ = P'.φ) (hρ : P.ρ = P'.ρ) :
    Clock.graphPath (h.solution S hlo hhi X) = Clock.graphPath (h'.solution S hlo hhi X) := by
  rcases le_total n m with hn|hm
  · exact h.agree_le h' S hlo hhi X hn hφ hρ
  · exact (h'.agree_le h S hlo hhi X hm hφ.symm hρ.symm).symm

theorem agree_profile (hφ : P.φ = P'.φ) (hρ : P.ρ = P'.ρ) :
    S.profile P A (h.solution S hlo hhi X) = S.profile P' A (h'.solution S hlo hhi X) := by
  unfold Strip.profile
  rw [hφ,h.agree h' S hlo hhi X hφ hρ]

end Prepared

end GsqgSingular.SlowGraph
