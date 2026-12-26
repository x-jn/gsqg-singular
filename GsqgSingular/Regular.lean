/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RegularSpec
public import GsqgSingular.ClosedGradient
public import GsqgSingular.OffConclusion
public import GsqgSingular.OffLimitSingular
public import GsqgSingular.CausalObservedSobolev
public import GsqgSingular.CausalObservedPointwise

@[expose] public section

/-! # Simultaneous subcritical continuity for the singular solution -/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.Causal.Observed.Diagonal

open ClosedTrace StripLimit
open scoped ContDiff

variable {α b T M : ℝ} {f z : Field} {χ : Path} {u : Velocity} {A B : ℝ → ℝ}

set_option maxHeartbeats 1400000
set_option maxRecDepth 7200

theorem History.sobolev_path (h : History α b T f χ u z M A B)
    (ha : 1 < α) (hb : 0 < b) (p : ℝ) (hp : 0 < p) : SobolevPath T p u := by
  intro t ht
  obtain ⟨hw,_,h₁,h₂,_,hi,hu,hd,_⟩ := h.sobolev ha hb hp t ht
  refine ⟨hw,h₁,h₂,?_,hu,hd⟩
  intro s hs
  exact ⟨(hi s hs).1,(hi s hs).2.1⟩

theorem CompleteHistory.traces (h : CompleteHistory α b T f χ u z M A B)
    (ha : 1 < α) (hu : α ≤ 2) (hb : 0 < b) : Traces α T χ u z := by
  obtain ⟨h,hf,hv,_⟩ := h
  have o := h.1
  have hT := o.blowup.2.1.le
  have he : closeScalar T χ z T = z := by simp [closeScalar]
  have hp : Periodic (closeScalar T χ z T) := by rw [he]; exact o.periodic
  have hc : ¬ CriticalAtZero α (closeScalar T χ z T) := by rw [he]; exact o.critical

  refine ⟨(ClosedTrace.scalar o).1,(ClosedTrace.scalar o).2,
    fun _ hγ => scalar_holder hu o hγ,fun _ hγ => velocity_holder o hγ,
    h.sobolev_path ha hb,?_, h.not_pointwise_lipschitz hb,h.not_differentiable hb,
    fun m => ⟨hf.2 m,hv.2 m⟩⟩
  intro x
  have hvp := o.velocity.2.1 _ (right_mem_Icc.mpr hT)
  exact ⟨by simpa only [he] using hf.terminal_iff hT ha hu hp hc x,
    hv.terminal_iff hT hvp o.nonlip x⟩

theorem CompleteHistory.regular_breakdown (h : CompleteHistory α b T f χ u z M A B)
    (ha : 1 < α) (hu : α ≤ 2) (hb : 0 < b) : RegularBreakdownAt α T := by
  have ht := h.traces ha hu hb
  have hc := h.1.curl_laws
  obtain ⟨o,hp,⟨E,hE⟩,_⟩ := h.1
  exact ⟨f,χ,u,z,E,M,o.history hp hE hc,ht⟩

end GsqgSingular.Causal.Observed.Diagonal

namespace GsqgSingular

theorem regular_breakdown (α : ℝ) (ha : 1 < α) (hu : α < 2) (T : ℝ) (hp : 0 < T) :
    RegularBreakdownAt α T := by
  obtain ⟨b,hb,h⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (MainTheorems.complete_histories ha hu)).exists
  obtain ⟨_,_,_,_,_,_,_,hh⟩ := h.at_time hp
  exact hh.regular_breakdown ha hu.le hb

end GsqgSingular
