module

public import GsqgSingular.PropagatorFirstSpace

@[expose] public section

/-! # Summability of the actual coefficient paths in ev:norm

The raw coefficient test is needed before one passes to a Banach
space element. In particular a totalized sum cannot stand in for a
proof that a sequence of coefficients belongs to the graph space.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateGraph (GraphNorm Moving Observation)
open scoped ENNReal LateGraph.Moving

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] [Nonempty T]
    {W : Weights T} {E : Set ℝ} [CompactSpace E] {M : ℕ}
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (G : Grid) (K : ℝ≥0∞) (Z : GraphNorm W E M H)

theorem finite_iff_graphMode {B : ℝ}
    (hl : ∀ k (u : C(T,Jet E M)), weight W K k u ≤ B * graphMode Z K k u)
    (X : ℤ → C(T,Jet E M)) :
    Capped.Finite G K W X ↔ Summable (fun j => graphMode Z K (G.freq j) (X j)) := by
  constructor
  · intro hx
    have he := summable_graphMode Z G K hx.toSpace
    rwa [hx.coefficient] at he
  intro hx
  exact Summable.of_nonneg_of_le (fun _ => weight_nonneg ..)
    (fun _ => hl _ _) (hx.mul_left B)

theorem finite_iff_moving (P : Moving) (O : Observation E M H)
    (X : ℤ → C(P.Time,Jet E M)) :
    Capped.Finite G K P.W X ↔ Summable (fun j => graphMode (P.Z O) K (G.freq j) (X j)) := by
  apply finite_iff_graphMode G K _ (B := P.jetCost M)
  intro k u
  rw [← weight_cap P.W K k u]
  exact (P.weight_le_Z O _ k u).trans
    (mul_le_mul_of_nonneg_left (mode_le_graphMode _ _ _ _) (P.jetCost_pos M).le)

theorem graphMode_zero (k : ℝ) : graphMode Z K k 0 = 0 := by
  simp only [graphMode,LateGraph.Probe.value_zero,mul_zero,Finset.sum_const_zero,add_zero]

variable (ι : Jet E M →L[ℝ] Y) (O : Observation E M H)
    (he : ∀ x, Real.sqrt 2 * ‖ι x‖ = ‖O.embed x‖)

include he in
theorem moving_mode_on_support (P : Moving) (k : ℝ) (u : C(P.Time,Jet E M))
    (hu : height K k ≠ |k| → u = 0) :
    graphMode (P.Z O) K k u = graphIntegrand ι P.L P.radius P.v P.w k u := by
  by_cases hk : height K k = |k|
  · exact moving_graphMode ι P O he hk u
  rw [hu hk,← moving_graphMode ι P O he (height_top k) 0,
    graphMode_zero,graphMode_zero]

include he in
theorem finite_iff_moving_integrand (P : Moving) (X : ℤ → C(P.Time,Jet E M))
    (hx : ∀ j, height K (G.freq j) ≠ |G.freq j| → X j = 0) :
    Capped.Finite G K P.W X ↔
      Summable (fun j => graphIntegrand ι P.L P.radius P.v P.w (G.freq j) (X j)) := by
  rw [finite_iff_moving G K P O X]
  exact Iff.of_eq (congrArg (fun f : ℤ → ℝ => Summable f)
    (funext fun j => moving_mode_on_support K ι O he P _ _ (hx j)))

include he in
theorem moving_norm_eq (P : Moving) (u : Space G K P.W E M)
    (hu : ∀ j, height K (G.freq j) ≠ |G.freq j| → coeff u j = 0) :
    graphSeminorm (P.Z O) G K u =
      ∑' j, graphIntegrand ι P.L P.radius P.v P.w (G.freq j) (coeff u j) :=
  tsum_congr fun j => moving_mode_on_support K ι O he P _ _ (hu j)

namespace FirstWeights
variable {L η r₀ a : ℝ} {ρ : ℝ → ℝ} (D : FirstWeights L η r₀ a ρ)

include he in
theorem finite_iff_integrand (X : ℤ → C(Icc a 0,Jet E M)) :
    Capped.Finite G ∞ D.weights X ↔ Summable (fun j =>
      graphIntegrand ι L ρ (fun _ => r₀) (firstJetWeight η r₀) (G.freq j) (X j)) := by
  let : Nonempty (Icc a 0) := ⟨⟨a,left_mem_Icc.mpr D.start⟩⟩
  rw [finite_iff_graphMode G ∞ (D.graph O) (D.weight_le O ∞) X]
  exact Iff.of_eq (congrArg (fun f : ℤ → ℝ => Summable f)
    (funext fun j => D.mode_exact ι O he (G.freq j) (X j)))

include he in
theorem norm_eq (u : Space G ∞ D.weights E M) :
    D.seminorm O G ∞ u = ∑' j, graphIntegrand ι L ρ (fun _ => r₀)
      (firstJetWeight η r₀) (G.freq j) (coeff u j) :=
  tsum_congr fun j => D.mode_exact ι O he _ (coeff u j)

end FirstWeights
end GsqgSingular.Propagator
