/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.ClassicalConclusion
public import GsqgSingular.ClassicalHamiltonian
public import GsqgSingular.QuantitativeSpec
public import GsqgSingular.CausalObservedSharpSecants

@[expose] public section

/-! # The joint quantitative conclusion for a single prescribed orbit -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace GsqgSingular

open StripLimit
variable {α b T E M : ℝ} {f z : Field} {θ : Path} {u : Velocity} {A B : ℝ → ℝ}

set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

namespace Causal.Observed.Diagonal

open EndMap.Sharp

theorem CompleteHistory.increments (h : CompleteHistory α b T f θ u z M A B)
    (hb : 0 < b) : IncrementOrders T u := by
  have o := h.1.1
  have hc := h.1.2.2.2.2.2.2.2.1
  have he := h.1.2.2.2.2.2.2.1
  have hs := h.2.2.2.1
  exact ⟨(hs.order hb o hc he).1,(hs.order hb o hc he).2,fun I hi hI =>
    ⟨fun r hr => by
      obtain ⟨d,hd,_⟩ := secants_nonempty hi u r
      refine ⟨⟨d,hd⟩,2*M/r+1,?_⟩
      rintro _ ⟨t,ht,x,hx,rfl⟩
      have hbnd := o.velocity.2.2.2.2.1 t (hI ht)
      rw [add_comm (1 : ℝ)]
      refine add_le_add_left ?_ _
      have hM := (norm_nonneg _).trans (hbnd 0)
      exact div_le_div₀ (by positivity) ((dist_le_norm_add_norm _ _).trans
        ((add_le_add (hbnd x) (hbnd 0)).trans_eq (two_mul M).symm)) hr hx,
     hs.secant_orders hb o hc he hi hI⟩⟩

theorem CompleteHistory.quantitative (h : CompleteHistory α b T f θ u z M A B)
    (ha : 1 < α) (hu : α ≤ 2) (hb : 0 < b) : QuantitativeBreakdownAt α T := by
  have hd := h.traces ha hu hb
  have hi := h.increments hb
  have henv : CurlEnvelopes T u := h.2.2.2.2
  have hc := h.1.curl_laws
  obtain ⟨o,hp,⟨E,hE⟩,_⟩ := h.1
  have h₀ := o.history hp hE hc
  obtain ⟨hcl,hun,_⟩ := h₀.closed_uniqueness hd ha hu
  refine ⟨f,θ,u,z,E,M,h₀,hd,henv,hi,hcl,hun,?_⟩
  intro t ht
  let F := fun s => if s < T then θ s else z
  have hf : Continuous (F t) := (hcl.slice ht).1.continuous
  have hv := hcl.velocity_slice ht
  have hn : mean (F t) = mean f :=
    congrArg (fun a : ℝ => ((2*Real.pi)^2)⁻¹*a)
      (hcl.casimir ht (show ContDiff ℝ 1 (fun x : ℝ => x) from contDiff_id))
  refine ⟨⟨(hf.pow 2).continuousOn.integrableOn_compact Gradient.cell_compact,
    ((hv.fst.pow 2).add (hv.snd.pow 2)).continuousOn.integrableOn_compact
      Gradient.cell_compact⟩,hn.trans hE.blowup.1.mean_zero,hcl.distribution ht,?_,?_⟩
  · intro p hpos
    obtain ⟨h₁,_,h₂⟩ := hcl.moment ht hpos
    exact ⟨h₁,h₂⟩
  rcases ht.2.eq_or_lt with he|he
  · subst t
    simpa only [lt_self_iff_false,ite_false,Nat.cast_ofNat] using
      ClosedTrace.terminal_energy hu h₀ hcl
  obtain ⟨_,_,_,_,_,_,_,_,_,_,heq⟩ := hE.dynamics t ⟨ht.1,he⟩
  simpa only [ite_eq_left he,Nat.cast_ofNat] using heq

end Causal.Observed.Diagonal

theorem quantitative_breakdown (α : ℝ) (ha : 1 < α) (hu : α < 2) (T : ℝ) (hp : 0 < T) :
    QuantitativeBreakdownAt α T := by
  obtain ⟨b,hb,h⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (MainTheorems.complete_histories ha hu)).exists
  obtain ⟨_,_,_,_,_,_,_,hh⟩ := h.at_time hp
  exact hh.quantitative ha hu.le hb

end GsqgSingular
