/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.LatticeSynthesis
public import GsqgSingular.GraphKernelFourier

@[expose] public section

/-!
# Realizing the lattice sums as integrals against the first strip measure

This bridge permits pointwise application of the graph kernel inversion
theorem to capped paths. All identities hold for the chosen coefficients
at each lattice point, including zero.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 750000
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.Horizontal.Capped
open VerticalJet

variable {ι : Type*} [Fintype ι] {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {G : Grid} {K : ℝ≥0∞} {W : Weights T} {m : ℕ} {ε : ℝ}

namespace Grid

abbrev measure (G : Grid) := Mixed.first G.N G.positive

theorem embedding (G : Grid) : MeasurableEmbedding G.freq :=
  ⟨G.freq_injective, measurable_of_countable _, fun _ _ => ((Set.to_countable _).image _).measurableSet⟩

theorem preserves (G : Grid) : MeasurePreserving G.freq Measure.count G.measure where
  measurable := G.embedding.measurable
  map_eq := by
    rw [Measure.count, Measure.map_sum G.embedding.measurable.aemeasurable]
    simp only [Measure.map_dirac]
    rfl

theorem preserves_tuples (G : Grid) :
    MeasurePreserving (fun k : ι → ℤ => fun i => G.freq (k i)) Measure.count
      (GraphKernel.frequencies ι G.measure) := by
  rw [← pi_count]
  exact measurePreserving_pi _ _ (fun _ => G.preserves)

/-- The integral over the product measure is the countable sum over all
input tuples, with no factor of N or spatial period. -/
theorem tuples (G : Grid) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {f : (ι → ℝ) → X} (h : Integrable f (GraphKernel.frequencies ι G.measure)) :
    HasSum (fun k : ι → ℤ => f (fun i => G.freq (k i)))
      (∫ z, f z ∂GraphKernel.frequencies ι G.measure) := by
  have hm := G.preserves_tuples (ι := ι)
  have he : MeasurableEmbedding (fun k : ι → ℤ => fun i => G.freq (k i)) :=
    ⟨fun _ _ h => funext fun i => G.freq_injective (congrFun h i), hm.measurable,
      fun _ _ => ((Set.to_countable _).image _).measurableSet⟩
  have hi : Integrable (fun k : ι → ℤ => f (fun i => G.freq (k i))) Measure.count :=
    hm.integrable_comp_of_integrable h
  exact (integrable_count_iff.mp hi).of_norm.hasSum_iff.mpr
    ((count_integral hi).symm.trans (hm.integral_comp he f))

end Grid

/-- The representative is set to zero outside the lattice. -/
def spectrum (u : Space G K W (domain ε) m) (t : T) : ℝ → Jet (domain ε) m :=
  Function.extend G.freq (fun j => coeff u j t) (fun _ => 0)

@[simp] theorem spectrum_freq (u : Space G K W (domain ε) m) (t : T) (j : ℤ) :
    spectrum u t (G.freq j) = coeff u j t :=
  G.freq_injective.extend_apply _ _ j

theorem total_summable (u : Space G K W (domain ε) m) (t : T) :
    Summable (fun j => A (W.ω t) (G.freq j) (coeff u j t)) :=
  Summable.of_nonneg_of_le (fun _ => A_nonneg (W.ω_pos t).le _ _) (fun _ => unweight _ _ _ _ _)
    ((hasSum_weight u).summable.mul_left (W.w t))

theorem data (u : Space G K W (domain ε) m) (t : T) :
    GraphKernel.Data G.measure (W.ω t) (spectrum u t) := by
  refine ⟨G.embedding.stronglyMeasurable_extend StronglyMeasurable.of_discrete
    stronglyMeasurable_const, (Mixed.integrable_atoms_iff _).mpr ?_⟩
  change Summable (fun j => ‖A (W.ω t) (G.freq j) (spectrum u t (G.freq j))‖)
  simp only [spectrum_freq, Real.norm_of_nonneg (A_nonneg (W.ω_pos t).le _ _)]
  exact total_summable u t

theorem mass_le (u : Space G K W (domain ε) m) (t : T) :
    GraphKernel.mass G.measure (W.ω t) (spectrum u t) ≤ W.w t * ‖u‖ := by
  rw [GraphKernel.mass, Grid.measure, Mixed.first, Mixed.integral_atoms (data u t).finite]
  change (∑' j, A (W.ω t) (G.freq j) (spectrum u t (G.freq j))) ≤ _
  simp only [spectrum_freq]
  exact hasSum_le (fun _ => unweight _ _ _ _ _) (total_summable u t).hasSum
    ((hasSum_weight u).mul_left (W.w t))

theorem synth_spectrum (u : Space G K W (domain ε) m) (x : ℝ) (t : T) :
    StarProduct.synth G.measure (spectrum u t) x = synth G K W (domain ε) m x t u := by
  have hi := Push.integrable_phase (S := fun k => k) ((data u t).integrable (W.ω_pos t).le)
    measurable_id x
  rw [StarProduct.synth, Grid.measure, Mixed.first, Mixed.integral_atoms hi]
  change (∑' j, phase G j x • spectrum u t (G.freq j)) = _
  simp only [spectrum_freq]
  exact (synth_hasSum u x t).tsum_eq

end GsqgSingular.Horizontal.Capped
