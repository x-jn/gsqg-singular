/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepLineOnto
public import GsqgSingular.WeightedStepTraceRank

@[expose] public section

/-!
# The exact rank of the selected initial trace

The source and target weights are arbitrary. The target time interval
is assumed nonempty so that a constant path represents its value.
Every retained frequency in the low band contributes exactly one
complex dimension, at every vertical regularity order.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1400000

namespace GsqgSingular.WeightedStep

open Set MeasureTheory Propagator Hyperplane Horizontal.VerticalJet
open Band (Scales density)
open Horizontal (Weights)
open Horizontal.Capped (Grid Space coeff place coeff_place atIndex)
open scoped ENNReal

variable {α ε R s u δ L f D : ℝ} {φ : ℝ → ℝ} {M : ℕ}

theorem rank_lower {G : Grid} {H : ℝ≥0∞} {W : Weights (Icc u (0:ℝ))}
    (P : Submodule ℂ (Space G H W (domain ε) M)) [FiniteDimensional ℂ P]
    (I : Finset ℤ)
    (ht : ∀ j ∈ I, ∃ x : P, coeff x.val j ≠ 0 ∧ ∀ i : ℤ, i ≠ j → coeff x.val i = 0) :
    I.card ≤ Module.finrank ℂ P := by
  choose X hX using fun j : I => ht j j.property
  have hl : LinearIndependent ℂ X := by
    refine Fintype.linearIndependent_iff.mpr fun z hz i => ?_
    let π : P →ₗ[ℂ] Course ε M u :=
      (atIndex G H W (domain ε) M i).toLinearMap.comp P.subtype
    have he : z i • π (X i) = 0 := by
      calc
        _ = ∑ j, z j • π (X j) := by
          rw [Finset.sum_eq_single i]
          · intro j _ hne
            have h₀ : π (X j) = 0 := (hX j).2 i (fun h => hne (Subtype.ext h.symm))
            rw [h₀]
            refine ContinuousMap.ext fun t => ?_
            change z j • (0 : Jet (domain ε) M) = (0 : Jet (domain ε) M)
            exact smul_zero (z j)
          · intro hn
            exact False.elim (hn (Finset.mem_univ _))
        _ = π (∑ j, z j • X j) := by simp only [map_sum,map_smul]
        _ = 0 := by rw [hz,map_zero]
    exact (smul_eq_zero.mp he).resolve_right (hX i).1
  simpa only [Fintype.card_coe] using hl.fintype_card_le_finrank

variable [IsProbabilityMeasure (density φ)]
    {w : StripProfile α ε φ} {σ : Scales (α-1) R ε}
    {S : Schedule s 0 δ} {U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)}
    {Y : ℝ → Graph (density φ)} {F : Family ε M s}
    (h : SelectedAt w σ S U Y L f D F) (hs : s ≤ 0) (m : ℕ)
    (G : Grid) (K : ℝ) (J H : ℝ≥0∞)
    (V : Weights (Icc s (0:ℝ))) (W : Weights (Icc u (0:ℝ)))

theorem SelectedAt.start_atom {j : ℤ} (hj : j ∈ labels G K) (N : Course ε M s) :
    h.startCLM hs m G K J H V W (place G J V j N) =
      place G H W j (constantCLM u ε m (h.lift m (G.freq j) N)) := by
  refine Horizontal.Capped.ext fun i => ?_
  rw [SelectedAt.startCLM,splice_coeff,coeff_place G H W]
  by_cases hi : i = j
  · subst i
    rw [indicator_of_mem hj,coeff_place,ite_eq_left rfl,ite_eq_left rfl]
    rfl
  rw [ite_eq_right hi]
  by_cases hp : i ∈ labels G K
  · rw [indicator_of_mem hp,coeff_place,ite_eq_right hi,map_zero]
  · exact indicator_of_notMem hp _

theorem SelectedAt.exact_rank (hu : u ≤ 0) (hf : ∀ t ∈ Icc s 0, 0 < S.lam t)
    (hd : s < -D) (hD : 0 < D) :
    let P := LinearMap.range (h.startCLM hs m G K J H V W).toLinearMap
    FiniteDimensional ℂ P ∧ Module.finrank ℂ P =
      (labels_finite G (min K (7/2))).toFinset.card := by
  intro P
  obtain ⟨B,hB,hcard,hmem⟩ := h.start_rank hs m G K J H V W
  let _hB : FiniteDimensional ℂ B := hB
  have hle : P ≤ B := by
    rintro _ ⟨N,rfl⟩
    exact hmem N
  let _hP : FiniteDimensional ℂ P := Submodule.finiteDimensional_of_le hle
  refine ⟨inferInstance,le_antisymm ((Submodule.finrank_mono hle).trans hcard)
    (rank_lower P _ ?_)⟩
  intro j hj
  have hj' := (labels_finite G (min K (7/2))).mem_toFinset.mp hj
  have hK : j ∈ labels G K := ⟨hj'.1,(le_min_iff.mp hj'.2).1⟩
  obtain ⟨N,hn⟩ := h.lift_nonzero m hf hd hD (label_freq hj') (le_min_iff.mp hj'.2).2
  let X := constantCLM u ε m (h.lift m (G.freq j) N)
  have hx : X ≠ 0 := fun he => hn (congrArg
    (fun p : Course ε m u => p ⟨0,right_mem_Icc.mpr hu⟩) he)
  have hm : place G H W j X ∈ P :=
    ⟨place G J V j N,h.start_atom hs m G K J H V W hK N⟩
  refine ⟨⟨_,hm⟩,?_,?_⟩
  · change coeff (place G H W j X) j ≠ 0
    rwa [coeff_place,ite_eq_left rfl]
  · intro i hi
    change coeff (place G H W j X) i = 0
    rw [coeff_place,ite_eq_right hi]

end GsqgSingular.WeightedStep
