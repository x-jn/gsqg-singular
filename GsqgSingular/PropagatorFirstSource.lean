module

public import GsqgSingular.PropagatorFirstPrice

@[expose] public section

/-! # Completeness of the first source space at infinite cap -/

noncomputable section
namespace GsqgSingular.Propagator.FirstWeights

open Set Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateGraph (Observation)
open scoped ENNReal

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000

variable {L η r₀ a P : ℝ} {ρ : ℝ → ℝ}
    {E : Set ℝ} [CompactSpace E] {M : ℕ}
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (D : FirstWeights L η r₀ a ρ) (O : Observation E M H) (G : Grid)
    (hp : P ∈ Icc 1 (L^20))

include hp in
theorem source_summable (u : Space G ∞ D.weights E M) :
    Summable (fun j => D.sourceMode O P (G.freq j) (coeff u j)) := by
  let : Nonempty (Icc a 0) := ⟨⟨a,left_mem_Icc.mpr D.start⟩⟩
  exact Summable.of_nonneg_of_le (fun j => (graphMode_nonneg ..).trans
    (D.mode_le_sourceMode O hp (G.freq j) (coeff u j)))
    (fun _ => (D.sourceMode_bounds O hp _ _).2)
    ((summable_graphMode (D.graph O) G ∞ u).mul_left (L^82))

include hp in
theorem finite_iff_source (X : ℤ → C(Icc a 0,Jet E M)) :
    Capped.Finite G ∞ D.weights X ↔
      Summable (fun j => D.sourceMode O P (G.freq j) (X j)) := by
  let : Nonempty (Icc a 0) := ⟨⟨a,left_mem_Icc.mpr D.start⟩⟩
  constructor
  · intro hx
    have he := D.source_summable O G hp hx.toSpace
    rwa [hx.coefficient] at he
  intro hx
  exact (finite_iff_graphMode G ∞ (D.graph O) (D.weight_le O ∞) X).mpr
    (Summable.of_nonneg_of_le (fun _ => graphMode_nonneg ..)
      (fun _ => D.mode_le_sourceMode O hp _ _) hx)

def sourceSeminorm (hp : P ∈ Icc 1 (L^20)) : Seminorm ℂ (Space G ∞ D.weights E M) :=
  Seminorm.of (fun u => ∑' j, D.sourceMode O P (G.freq j) (coeff u j))
    (fun u v => hasSum_le (fun j => by rw [coeff_add]; exact D.sourceMode_add O hp _ _ _)
      (D.source_summable O G hp _).hasSum
      ((D.source_summable O G hp u).hasSum.add (D.source_summable O G hp v).hasSum))
    (fun z u => by simp only [coeff_smul,sourceMode_smul,tsum_mul_left])

theorem source_norm (u : Space G ∞ D.weights E M) :
    D.sourceSeminorm O G hp u =
      ∑' j, D.sourceMode O P (G.freq j) (coeff u j) := rfl

theorem source_comparison :
    NormComparison (D.sourceSeminorm O G hp) (η^(M+1))⁻¹
      (L^82 * (Real.sqrt 2+((M:ℝ)+1))) := by
  let : Nonempty (Icc a 0) := ⟨⟨a,left_mem_Icc.mpr D.start⟩⟩
  have hc := D.comparison O G ∞
  refine ⟨hc.lower_pos,by positivity,?_,?_⟩
  · intro u
    refine (hc.lower u).trans (mul_le_mul_of_nonneg_left ?_ hc.lower_pos.le)
    exact hasSum_le (fun j => D.mode_le_sourceMode O hp _ _)
      (summable_graphMode (D.graph O) G ∞ u).hasSum (D.source_summable O G hp u).hasSum
  intro u
  rw [mul_assoc (L^82)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hc.upper u) (by positivity))
  exact hasSum_le (fun j => (D.sourceMode_bounds O hp _ _).2)
    (D.source_summable O G hp u).hasSum
    ((summable_graphMode (D.graph O) G ∞ u).hasSum.mul_left (L^82))

end GsqgSingular.Propagator.FirstWeights
