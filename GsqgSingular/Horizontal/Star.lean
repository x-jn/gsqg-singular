/- Adapted from Jianuo Xu, https://github.com/x-jn/gsqg-blowup, Gsqg/Star.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0.
   https://creativecommons.org/licenses/by/4.0/
   Imports and namespace changed for the present strip construction. -/
module

public import GsqgSingular.Horizontal.Wiener

@[expose] public section

/-!
# The explicit mixed convolution formula (nl:star)

At an atomic output only the convolution of the atomic inputs contributes.
At a nonatomic output both continuous–atomic pairings occur in addition to
Lebesgue convolution. The formulas below allow infinite nonnegative inputs.
-/

open MeasureTheory Filter Set
open scoped ENNReal

noncomputable section
namespace GsqgSingular.Horizontal.Star
open Mixed

/-- Convolution with the second argument sampled on a frequency lattice. -/
def shifts (a : ℤ ↪ ℝ) (f g : ℝ → ℝ≥0∞) (k : ℝ) : ℝ≥0∞ :=
  ∑' i : ℤ, f (k - a i) * g (a i)

theorem measurable_shifts (a : ℤ ↪ ℝ) {f g : ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (shifts a f g) :=
  Measurable.tsum (f := fun i k => f (k - a i) * g (a i)) (fun _ => by fun_prop)

theorem lintegral_atoms_weighted (a : ℤ ↪ ℝ) (f φ : ℝ → ℝ≥0∞) :
    (∫⁻ k, φ k ∂(atoms a).withDensity f) = ∑' i : ℤ, f (a i) * φ (a i) := by
  simp [atoms, withDensity_sum, dirac_withDensity, lintegral_sum_measure,
    lintegral_smul_measure]

/-- When both arguments live on the lattice, addition stays on the
lattice. Reindexing the two sums gives the discrete convolution. -/
theorem atomic_convolution (a : ℤ ↪ ℝ) (ha : ∀ i j, a (i + j) = a i + a j)
    (f g : ℝ → ℝ≥0∞) :
    (atoms a).withDensity f ∗ (atoms a).withDensity g =
      (atoms a).withDensity (shifts a f g) := by
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  rw [Measure.conv_comm, Measure.lintegral_conv hφ]
  simp_rw [lintegral_atoms_weighted, shifts, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  conv_rhs => rw [tsum_comm]
  refine tsum_congr fun i => ?_
  conv_rhs => rw [← (Equiv.addRight i).tsum_eq]
  refine tsum_congr fun j => ?_
  rw [show Equiv.addRight i j = j + i from rfl, ha, add_sub_cancel_right]
  rw [add_comm (a j) (a i)]
  ac_rfl

/-- The continuous contribution of one lattice input is a series of
translates, with no spurious point mass at an integer output. -/
theorem continuous_atomic (a : ℤ ↪ ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (g : ℝ → ℝ≥0∞) :
    volume.withDensity f ∗ (atoms a).withDensity g =
      volume.withDensity (shifts a f g) := by
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  rw [Measure.conv_comm, Measure.lintegral_conv hφ, lintegral_atoms_weighted,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_shifts a hf) hφ]
  simp only [Pi.mul_apply, shifts, ← ENNReal.tsum_mul_right]
  rw [lintegral_tsum (f := fun i k => f (k - a i) * g (a i) * φ k)
    (fun _ => (by fun_prop : Measurable _).aemeasurable)]
  refine tsum_congr fun i => ?_
  rw [lintegral_withDensity_eq_lintegral_mul _ hf (by fun_prop),
    ← lintegral_const_mul _ (by fun_prop)]
  conv_rhs => rw [← lintegral_add_left_eq_self _ (a i)]
  refine lintegral_congr fun k => ?_
  simp only [Pi.mul_apply, add_sub_cancel_left]
  ac_rfl

/-- The density of the absolutely continuous part before inserting the
discrete coefficients. -/
def diffuse (f g : ℝ → ℝ≥0∞) : ℝ → ℝ≥0∞ :=
  (g ⋆ₗ f) + shifts integers f g + shifts integers g f

theorem measurable_diffuse {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    Measurable (diffuse f g) :=
  ((measurable_lconvolution volume hg hf).add (measurable_shifts integers hf)).add
    (measurable_shifts integers hg)

/-- The two branches of (nl:star), using the discrete coefficients at
every integer, including the zero mode. -/
def explicitStar (f g : ℝ → ℝ≥0∞) : ℝ → ℝ≥0∞ :=
  assemble (diffuse f g) (fun n => shifts integers f g n)

theorem measurable_explicitStar {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    Measurable (explicitStar f g) := by
  apply (measurable_diffuse hf hg).measurable_of_countable_ne
  apply (countable_range integers).mono
  intro k hk
  by_contra h
  exact hk (by simp [explicitStar, assemble, h])

theorem explicitStar_int (f g : ℝ → ℝ≥0∞) (n : ℤ) :
    explicitStar f g n = ∑' i : ℤ, f ((n : ℝ) - i) * g i := by
  rw [explicitStar, assemble_int]
  rfl

theorem explicitStar_off_grid (f g : ℝ → ℝ≥0∞) {k : ℝ} (hk : k ∉ range integers) :
    explicitStar f g k = (∫⁻ y, f (k-y) * g y) +
      ∑' i : ℤ, (f (k-i) * g i + f i * g (k-i)) := by
  rw [explicitStar, assemble, dite_eq_right hk, diffuse, tsum_add]
  simp only [Pi.add_apply, shifts, integers_apply, lconvolution_def, add_assoc]
  congr 1
  · apply lintegral_congr
    intro y
    rw [mul_comm, sub_eq_add_neg, add_comm]
  · congr 1
    exact tsum_congr fun i => mul_comm _ _


/-- The explicit formula really represents convolution of the two
mixed measures. Both cross terms contribute only to the diffuse part. -/
theorem explicitStar_spec {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    mixed.withDensity (explicitStar f g) = mixed.withDensity f ∗ mixed.withDensity g := by
  have had : explicitStar f g =ᵐ[atoms integers] shifts integers f g :=
    ae_atoms_iff.mpr fun n => assemble_int _ _ n
  have hv : explicitStar f g =ᵐ[volume] diffuse f g := assemble_ae _ _
  rw [mixed, withDensity_add_measure, withDensity_congr_ae hv, withDensity_congr_ae had,
    withDensity_add_measure, withDensity_add_measure,
    Measure.conv_add, Measure.add_conv, Measure.add_conv,
    Measure.conv_comm ((volume : Measure ℝ).withDensity f) (volume.withDensity g),
    conv_withDensity_eq_lconvolution hg hf,
    Measure.conv_comm ((atoms integers).withDensity f) (volume.withDensity g),
    continuous_atomic integers hg f, continuous_atomic integers hf g,
    atomic_convolution integers (by simp), diffuse,
    withDensity_add_right _ (measurable_shifts integers hg),
    withDensity_add_right _ (measurable_shifts integers hf)]
  have h : ∀ x y z w : Measure ℝ, x + y + z + w = (x + z) + (y + w) := by
    intros
    ac_rfl
  exact h _ _ _ _

/-- (nl:star) for nonnegative densities. Equality a.e. with respect to
𝔪 implies equality at *each* integer. -/
theorem nl_star {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    Wiener.star mixed f g =ᵐ[mixed] explicitStar f g := by
  unfold Wiener.star
  rw [← explicitStar_spec hf hg]
  exact Measure.rnDeriv_withDensity _ (measurable_explicitStar hf hg)

theorem nl_star_atom {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (n : ℤ) :
    Wiener.star mixed f g n = ∑' i : ℤ, f ((n : ℝ) - i) * g i :=
  ((ae_mixed_iff.mp (nl_star hf hg)).2 n).trans (explicitStar_int f g n)

/-- A pure density in either factor cannot generate a discrete wave
coefficient. This includes the output zero mode. -/
theorem nl_star_pure {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (h : (∀ n : ℤ, f n = 0) ∨ (∀ n : ℤ, g n = 0)) (k : ℤ) :
    Wiener.star mixed f g k = 0 := by
  rw [nl_star_atom hf hg]
  rcases h with h | h
  · simp_rw [← Int.cast_sub, h]
    simp
  · simp [h]

/-- At the first strip all outputs are discrete, with the spacing 1/N. -/
theorem first_strip (N : ℕ) (hN : 0 < N) {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (n : ℤ) :
    Wiener.star (first N hN) f g ((n : ℝ) / N) =
      ∑' i : ℤ, f ((n : ℝ) / N - (i : ℝ) / N) * g ((i : ℝ) / N) := by
  let a := firstGrid N hN
  have ha : ∀ i j, a (i + j) = a i + a j := by simp [a, add_div]
  have he : Wiener.star (atoms a) f g =ᵐ[atoms a] shifts a f g := by
    rw [Wiener.star, atomic_convolution a ha]
    exact Measure.rnDeriv_withDensity _ (measurable_shifts a hf)
  exact ae_atoms_iff.mp he n

end GsqgSingular.Horizontal.Star
