/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.Lattice
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

/-!
# Absolute summation over the complete set of frequency tuples

There is no divisibility or support assumption on any of the inputs.
Multiplication of their scalar ℓ¹ norms gives exactly the sum over all
frequency tuples. The arity can be any finite cardinal.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000
open MeasureTheory
open scoped ENNReal
namespace GsqgSingular.Horizontal.Capped
open VerticalJet

variable {ι : Type*} [Fintype ι]

theorem pi_count :
    Measure.pi (fun _ : ι => (Measure.count : Measure ℤ)) = Measure.count := by
  apply Measure.ext_of_singleton
  intro x
  simp [Measure.pi_singleton]

theorem count_integral {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {f : A → X} (hf : Integrable f Measure.count) :
    (∫ i, f i ∂Measure.count) = ∑' i, f i := by
  simp [integral_countable hf, measureReal_def]

theorem tuple_sum {𝕜 : Type*} [RCLike 𝕜] {f : ι → ℤ → 𝕜}
    (hf : ∀ i, Summable (fun k => ‖f i k‖)) :
    Summable (fun k : ι → ℤ => ‖∏ i, f i (k i)‖) ∧
    (∑' k : ι → ℤ, ∏ i, f i (k i)) = ∏ i, ∑' k, f i k := by
  have h (i : ι) : Integrable (f i) Measure.count := integrable_count_iff.mpr (hf i)
  have ht := Integrable.fintype_prod (μ := fun _ => Measure.count) h
  rw [pi_count] at ht
  refine ⟨integrable_count_iff.mp ht, ?_⟩
  rw [← count_integral ht, ← pi_count, integral_fintype_prod_eq_prod (E := fun _ => ℤ)
    (μ := fun _ => Measure.count) f]
  exact Finset.prod_congr rfl fun i _ => count_integral (h i)

variable {G : Grid} {K : ℝ≥0∞} {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {U : ι → Weights T} {E : Set ℝ} [CompactSpace E] {m : ℕ}

/-- The scalar majorant from the complete collection of input paths. -/
def major (u : ∀ i, Space G K (U i) E m) (k : ι → ℤ) :=
  ∏ i, weight (U i) K (G.freq (k i)) (coeff (u i) (k i))

theorem major_nonneg (u : ∀ i, Space G K (U i) E m) (k : ι → ℤ) : 0 ≤ major u k :=
  Finset.prod_nonneg fun _ _ => weight_nonneg _ _ _ _

theorem major_sum (u : ∀ i, Space G K (U i) E m) :
    HasSum (major u) (∏ i, ‖u i‖) := by
  let f := fun i k => weight (U i) K (G.freq k) (coeff (u i) k)
  have h (i : ι) : HasSum (f i) ‖u i‖ := hasSum_weight (u i)
  obtain ⟨hs,he⟩ := tuple_sum (f := f) (fun i => (h i).summable.congr fun k =>
    (Real.norm_of_nonneg (weight_nonneg _ _ _ _)).symm)
  have hh : Summable (major u) := hs.of_norm
  exact hh.hasSum_iff.mpr (he.trans (Finset.prod_congr rfl fun i _ => (h i).tsum_eq))

end GsqgSingular.Horizontal.Capped
