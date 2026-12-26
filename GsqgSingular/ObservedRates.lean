/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.ObservedTerminal
public import GsqgSingular.CausalObservedResult

@[expose] public section

/-! # Direct laws for curl and the singular endpoint -/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.Causal.Observed.Diagonal

open MeasureTheory
open scoped ContDiff ENNReal NNReal
variable {α b T : ℝ} {f z : Field} {θ : Path} {u : Velocity}
  {M : ℝ} {A B : ℝ → ℝ}

set_option maxHeartbeats 1900000
set_option maxRecDepth 8000

theorem History.curl_laws (h : History α b T f θ u z M A B) : CurlLaws T u := by
  obtain ⟨hp,_,_,_,hr,_⟩ := h
  obtain ⟨h₁,h₂,h₃,_⟩ := hp.physical
  obtain ⟨_,h₄,_,h₅,h₆⟩ := hr
  exact ⟨h₁,h₂,h₃,h₄,h₅,fun p hp => (h₆ p hp).1⟩

theorem History.point_breakdown (h : History α b T f θ u z M A B) :
    PointBreakdownAt α T := by
  have hc := h.curl_laws
  obtain ⟨o,ht,⟨E,hE⟩,_⟩ := h
  exact o.breakdown ht hE hc

theorem Result.point_breakdown (h : Result α b) (hp : 0 < T) :
    PointBreakdownAt α T := by
  obtain ⟨_,_,_,_,_,_,_,h₁⟩ := h.at_time hp
  exact h₁.point_breakdown

end GsqgSingular.Causal.Observed.Diagonal
