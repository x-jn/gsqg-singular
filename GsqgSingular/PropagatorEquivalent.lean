module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-! # Equivalent norms on the coefficient spaces -/

noncomputable section
namespace GsqgSingular.Propagator

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

structure NormComparison (p : Seminorm ℂ E) (A B : ℝ) : Prop where
  lower_pos : 0 < A
  upper_nonneg : 0 ≤ B
  lower : ∀ x, ‖x‖ ≤ A * p x
  upper : ∀ x, p x ≤ B * ‖x‖

namespace NormComparison

variable {p : Seminorm ℂ E} {A B : ℝ} (h : NormComparison p A B)

include h

theorem eq_zero (x : E) : p x = 0 ↔ x = 0 := by
  refine ⟨fun he => ?_,fun hx => by rw [hx,map_zero]⟩
  have hx := h.lower x
  rw [he,mul_zero] at hx
  exact norm_le_zero_iff.mp hx

theorem lipschitz : LipschitzWith ⟨B,h.upper_nonneg⟩ p := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  exact (p.norm_sub_map_le_sub x y).trans (h.upper _)

theorem tendsto_iff {I : Type*} {l : Filter I} {u : I → E} {x : E} :
    Tendsto u l (𝓝 x) ↔ Tendsto (fun i => p (u i - x)) l (𝓝 0) := by
  constructor
  · intro hu
    have ht := (h.lipschitz.continuous.tendsto _).comp
      (hu.sub (tendsto_const_nhds (x := x)))
    rw [sub_self,map_zero] at ht
    exact ht
  · intro hu
    have ht := hu.const_mul A
    rw [mul_zero] at ht
    exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun _ => h.lower _) ht)

theorem complete [CompleteSpace E] (u : ℕ → E)
    (hu : ∀ δ > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, p (u m - u n) < δ) :
    ∃ v, Tendsto (fun n => p (u n - v)) atTop (𝓝 0) := by
  have hc : CauchySeq u := by
    apply Metric.cauchySeq_iff.mpr
    intro δ hδ
    obtain ⟨N,hN⟩ := hu _ (div_pos hδ h.lower_pos)
    refine ⟨N,fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    exact (h.lower _).trans_lt ((lt_div_iff₀' h.lower_pos).mp (hN m hm n hn))
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨v,h.tendsto_iff.mp hv⟩

end NormComparison
end GsqgSingular.Propagator
