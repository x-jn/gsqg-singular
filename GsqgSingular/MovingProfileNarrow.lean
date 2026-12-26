/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphWindow

@[expose] public section

/-! # Slow background at the prescribed observation order -/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 950000
open Set MeasureTheory
open scoped ENNReal ContDiff
namespace GsqgSingular.SlowGraph.Clock
open Causal Horizontal Horizontal.Capped Horizontal.VerticalJet
open GraphLevel

variable {T ε r R b : ℝ} {C : Clock T} {G : Grid} {m n : ℕ}
    {κ : ℝ → ℝ → ℝ} {φ lam : ℝ → ℝ} {Ψ : Causal.Time T → Field} {β ν : Scalar T}
    {u : C.Paths G (domain ε) m}

theorem rescaled_at (hn : n ≤ m) (he : 0 < ε) (he' : ε ≤ 1/10) (h : C.Reserve 0 m)
    (u : C.Paths G (domain ε) m) (t : Causal.Time T) :
    Estimates.Bounded (Estimates.domain ε) n (2^n*‖u‖)
      (Estimates.rescale (graphPath u) t (C.scale t)) := by
  let V := toFirst G (free_bound (ε := ε) h) u
  have hV : ‖V‖ ≤ ‖u‖ := extension_norm (free_bound h) u
  have hv := GraphLevel.ErrorMode.Time.rescaled_to_order C.time.le he he' hn V t
  have hw : (removeRadius C.physical).w t = 1 := rfl
  rw [hw,mul_one] at hv
  rw [Estimates.domain,bands_eq_domain]
  refine (hv.enlarge (mul_le_mul_of_nonneg_left hV (by positivity))).congr ?_
  intro z _
  change (value 0 (synth G ∞ C.weights (domain ε) m (C.scale t*z.1) (C.clip t) u) z.2).re =
    (value 0 (StarProduct.synth G.measure (Weights.coeff V)
      (C.scale t*z.1) (C.clip t)) z.2).re
  rw [show V = toFirst G (free_bound (ε := ε) h) u from rfl,synth_first]

end GsqgSingular.SlowGraph.Clock

namespace GsqgSingular.SlowGraph
open Causal EarlyEnergy GraphLevel

variable {T ε H l B R lo hi t : ℝ} {m a n : ℕ}
    {p : Tuning} {P : Profile p.α ε m}

namespace Prepared
variable (h : Prepared P p.C H B lo hi R a l) (d : FrameData p H lo hi l)
    (ht : 0 < d.T) {X : ℝ → PreparedOld.Input p.α B l}
    (hX : ContinuousOn X (Icc 0 d.T))

theorem sheet_size_at (hn : n ≤ m) (hR : 0 ≤ R) (ha : m ≤ a) (ht' : t ∈ Icc 0 d.T) :
    Estimates.Bounded (Estimates.domain ε) n (2^n * sizeScale l)
      (Estimates.rescale (h.sheet d ht hX) t (d.lam t)) := by
  have hc := h.graph_conclusion d ht hX
  unfold Strip.conclusion at hc
  have hv := Clock.rescaled_at hn P.positive P.small
    (h.moment_order (frame d ht h.frequency) d.frequency.1 hR ha)
    (h.graph d ht hX) ⟨t,ht'⟩
  exact hv.enlarge (mul_le_mul_of_nonneg_left hc.small (by positivity : 0 ≤ (2:ℝ)^n))

end Prepared
end GsqgSingular.SlowGraph
end
