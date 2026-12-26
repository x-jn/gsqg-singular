/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepTraceLine
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

@[expose] public section

/-!
# Compactness of the moving initial trace on a fixed grid

The rank bound counts only modes of absolute frequency at most 7/2,
even if the source uses a much larger cap. It applies to the trace
with any prescribed finite number of vertical derivatives.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000

namespace GsqgSingular.WeightedStep

open Set MeasureTheory Propagator Hyperplane Horizontal.VerticalJet
open Band (Scales density)
open Horizontal (Weights)
open Horizontal.Capped (Grid Space coeff place)
open scoped ENNReal

variable {α ε R s u δ L f D : ℝ} {φ : ℝ → ℝ} {M : ℕ}
    [IsProbabilityMeasure (density φ)]
    {w : StripProfile α ε φ} {σ : Scales (α-1) R ε}
    {S : Schedule s 0 δ} {U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)}
    {Y : ℝ → Graph (density φ)} {F : Family ε M s}
    (h : SelectedAt w σ S U Y L f D F) (hs : s ≤ 0) (m : ℕ)
    (G : Grid) (K : ℝ) (J H : ℝ≥0∞)
    (V : Weights (Icc s (0:ℝ))) (W : Weights (Icc u (0:ℝ)))

theorem SelectedAt.start_rank :
    ∃ P : Submodule ℂ (Space G H W (domain ε) m),
      FiniteDimensional ℂ P ∧ Module.finrank ℂ P ≤
        (labels_finite G (min K (7/2))).toFinset.card ∧
        ∀ N, h.startCLM hs m G K J H V W N ∈ P := by
  classical

  choose Y₀ hY₀ using fun j => h.lift_line m (G.freq j)
  let I := (labels_finite G (min K (7/2))).toFinset
  let A := fun j => place G H W j (constantCLM u ε m (Y₀ j))
  let P := Submodule.span ℂ (I.image A : Set (Space G H W (domain ε) m))
  refine ⟨P,?_,?_,?_⟩
  · unfold P
    infer_instance
  · exact (finrank_span_finset_le_card (R := ℂ) (I.image A)).trans Finset.card_image_le
  intro N
  rw [SelectedAt.startCLM,splice_apply]
  apply Submodule.sum_mem
  intro j hj
  change place G H W j (constantCLM u ε m (h.lift m (G.freq j) (coeff N j))) ∈ P
  by_cases hk : 7/2 < |G.freq j|
  · rw [h.lift_high _ _ _ hk,map_zero,map_zero]
    exact P.zero_mem
  obtain ⟨z,hz⟩ := hY₀ j (coeff N j)
  rw [hz,_root_.map_smul,_root_.map_smul]
  apply P.smul_mem
  apply Submodule.subset_span
  refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j,?_,rfl⟩)
  have hh := (labels_finite G K).mem_toFinset.mp hj
  exact (labels_finite G (min K (7/2))).mem_toFinset.mpr
    ⟨hh.1,le_min hh.2 (not_lt.mp hk)⟩

theorem SelectedAt.compact_start :
    IsCompactOperator (h.startCLM hs m G K J H V W) := by
  obtain ⟨P,hP,_,hN⟩ := h.start_rank hs m G K J H V W
  have hi := (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ) (E := P)).mpr hP
  exact (hi.comp_clm ((h.startCLM hs m G K J H V W).codRestrict P hN)).clm_comp P.subtypeL

end GsqgSingular.WeightedStep

