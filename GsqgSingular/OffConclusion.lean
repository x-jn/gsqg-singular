/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.ObservedConclusion
public import GsqgSingular.OffHistory

@[expose] public section

/-! # All spatial derivatives extend locally off the singular point -/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.MainTheorems

open Causal.Observed.Diagonal

variable {α : ℝ}

theorem complete_histories (ha : 1 < α) (hu : α < 2) :
    ∀ᶠ b : ℝ in atTop, FullResult α b :=
  (observed ha hu).mono fun _ h => h.complete ha hu

end GsqgSingular.MainTheorems

namespace GsqgSingular

theorem spatial_breakdown (α : ℝ) (ha : 1 < α) (hu : α < 2) (T : ℝ) (hp : 0 < T) :
    SpatialBreakdownAt α T := by
  obtain ⟨b,hb⟩ := (MainTheorems.complete_histories ha hu).exists
  obtain ⟨f,θ,u,z,M,A,B,h,hθ,hu',_⟩ := hb.at_time hp
  have hc := h.curl_laws
  obtain ⟨o,ht,⟨E,hE⟩,_⟩ := h
  exact ⟨f,θ,u,z,E,M,o.history ht hE hc,
    fun t ht x hx => ⟨hθ.1 t ht x hx,hu'.1 t ht x hx⟩,
    fun m => ⟨hθ.2 m,hu'.2 m⟩⟩

end GsqgSingular
