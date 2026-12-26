module

public import GsqgSingular.PropagatorGraphMode
public import GsqgSingular.PropagatorEquivalent

@[expose] public section

/-! # Banach space comparison for the graph path norm in ev:norm -/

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
    (Z : GraphNorm W E M H) (G : Grid) (K : ℝ≥0∞)

theorem summable_graphMode (u : Space G K W E M) :
    Summable (fun j => graphMode Z K (G.freq j) (coeff u j)) :=
  Summable.of_nonneg_of_le (fun _ => graphMode_nonneg Z K _ _)
    (fun _ => graphMode_bound Z K _ _) ((hasSum_weight u).summable.mul_left Z.cost)

def graphSeminorm : Seminorm ℂ (Space G K W E M) :=
  Seminorm.of (fun u => ∑' j, graphMode Z K (G.freq j) (coeff u j))
    (fun u v => hasSum_le (fun j => by rw [coeff_add]; exact graphMode_add Z K _ _ _)
      (summable_graphMode Z G K _).hasSum
      ((summable_graphMode Z G K u).hasSum.add (summable_graphMode Z G K v).hasSum))
    (fun z u => by simp only [coeff_smul,graphMode_smul,tsum_mul_left])

theorem graphSeminorm_eq (u : Space G K W E M) :
    graphSeminorm Z G K u = ∑' j, graphMode Z K (G.freq j) (coeff u j) := rfl

theorem graphSeminorm_compare {B : ℝ} (hB : 0 < B)
    (hl : ∀ k (u : C(T,Jet E M)), weight W K k u ≤ B * graphMode Z K k u) :
    NormComparison (graphSeminorm Z G K) B Z.cost := by
  refine ⟨hB,add_nonneg Z.energy.nonneg
    (Finset.sum_nonneg fun i _ => (Z.jet i).nonneg),?_,?_⟩
  · exact fun u => hasSum_le (fun _ => hl _ _) (hasSum_weight u)
      ((summable_graphMode Z G K u).hasSum.mul_left B)
  · exact fun u => hasSum_le (fun _ => graphMode_bound Z K _ _)
      (summable_graphMode Z G K u).hasSum ((hasSum_weight u).mul_left Z.cost)

theorem moving_compare (P : Moving) (O : Observation E M H) :
    NormComparison (graphSeminorm (P.Z O) G K) (P.jetCost M) (Real.sqrt 2+((M:ℝ)+1)) := by
  rw [← P.Z_cost O]
  apply graphSeminorm_compare _ _ _ (P.jetCost_pos M)
  intro k u
  rw [← weight_cap P.W K k u]
  exact (P.weight_le_Z O _ k u).trans
    (mul_le_mul_of_nonneg_left (mode_le_graphMode _ _ _ _) (P.jetCost_pos M).le)

/-- The continuous discount used for shift estimates also yields
a complete equivalent norm at each fixed finite cap. -/
def rampSeminorm (Z : GraphNorm W E M H) (G : Grid) (K : ℝ) :
    Seminorm ℂ (Space G (ENNReal.ofReal K) W E M) :=
  Seminorm.of Z.mass (fun u v => Z.mass_add u v) (by
    intro z u
    simp only [GraphNorm.mass,coeff_smul,GraphNorm.mode,probe_smul]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro j
    rw [← Finset.mul_sum,mul_left_comm,← mul_add])

theorem ramp_compare (P : Moving) (O : Observation E M H) (K : ℝ) :
    NormComparison (rampSeminorm (P.Z O) G K) (P.jetCost M) (Real.sqrt 2+((M:ℝ)+1)) :=
  ⟨P.jetCost_pos _,by positivity,fun u => (P.Z_compare O u).2,fun u => (P.Z_compare O u).1⟩

end GsqgSingular.Propagator
