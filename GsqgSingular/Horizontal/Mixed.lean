/- Adapted from Jianuo Xu, https://github.com/x-jn/gsqg-blowup, Gsqg/Mixed.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0.
   https://creativecommons.org/licenses/by/4.0/
   Imports and namespace changed for the present strip construction. -/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-!
# Horizontal frequency measures

Section 3, “The algebra of the horizontal variable”, and Section 5,
the general and first strip. The mixed measure lives on ℝ. Every integer
has its own mass one, independent of the representative of the Lebesgue
density. The first strip instead uses counting measure on the grid ℤ/N.
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace GsqgSingular.Horizontal.Mixed

/-- Counting measure on a frequency grid, expressed as a sum of point masses. -/
def atoms (g : ℤ ↪ ℝ) : Measure ℝ :=
  Measure.sum fun n : ℤ => Measure.dirac (g n)

/-- The general strip lattice. -/
def integers : ℤ ↪ ℝ := ⟨fun n => (n : ℝ), Int.cast_injective⟩

/-- The lattice of the first strip, with angular period 2πN. -/
def firstGrid (N : ℕ) (hN : 0 < N) : ℤ ↪ ℝ where
  toFun n := (n : ℝ) / N
  inj' := by
    intro n m h
    have nz : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    exact Int.cast_injective (div_left_inj₀ nz |>.mp h)

/-- The measure 𝔪 of §3.1. -/
def mixed : Measure ℝ := volume + atoms integers

/-- The measure 𝔪_N of §5.12, Step 2. It has no Lebesgue part. -/
def first (N : ℕ) (hN : 0 < N) : Measure ℝ := atoms (firstGrid N hN)

@[simp] theorem integers_apply (n : ℤ) : integers n = (n : ℝ) := rfl

@[simp] theorem firstGrid_apply (N : ℕ) (hN : 0 < N) (n : ℤ) :
    firstGrid N hN n = (n : ℝ) / N := rfl

@[simp] theorem atoms_singleton (g : ℤ ↪ ℝ) (n : ℤ) :
    atoms g {g n} = 1 := by
  rw [atoms, Measure.sum_apply_of_countable, tsum_eq_single n]
  · simp
  · intro i hi
    simp [hi]

@[simp] theorem atoms_compl (g : ℤ ↪ ℝ) : atoms g (range g)ᶜ = 0 := by
  rw [atoms, Measure.sum_apply_of_countable]
  simp

instance (g : ℤ ↪ ℝ) : SigmaFinite (atoms g) := by
  let S := insert (range g)ᶜ (range fun n : ℤ => ({g n} : Set ℝ))
  refine Measure.sigmaFinite_of_countable (S := S) ((countable_range _).insert _) ?_ ?_
  · rintro s (rfl | ⟨n, rfl⟩) <;> simp
  · refine eq_univ_of_forall fun x => ?_
    by_cases h : x ∈ range g
    · obtain ⟨n, rfl⟩ := h
      exact mem_sUnion.mpr ⟨{g n}, Or.inr ⟨n, rfl⟩, rfl⟩
    · exact mem_sUnion.mpr ⟨(range g)ᶜ, Or.inl rfl, h⟩

instance : SigmaFinite mixed := by unfold mixed; infer_instance
instance (N : ℕ) (hN : 0 < N) : SigmaFinite (first N hN) := by unfold first; infer_instance

theorem ae_atoms_iff {g : ℤ ↪ ℝ} {P : ℝ → Prop} :
    (∀ᵐ k ∂atoms g, P k) ↔ ∀ n : ℤ, P (g n) := by
  simp only [atoms, Measure.ae_sum_iff, ae_dirac_eq, eventually_pure]

theorem ae_mixed_iff {P : ℝ → Prop} :
    (∀ᵐ k ∂mixed, P k) ↔ (∀ᵐ k ∂volume, P k) ∧ ∀ n : ℤ, P n := by
  rw [mixed, ae_add_measure_iff, ae_atoms_iff]
  rfl

@[simp] theorem mixed_singleton (n : ℤ) : mixed {(n : ℝ)} = 1 := by
  rw [mixed, add_apply, Real.volume_singleton, zero_add]
  exact atoms_singleton integers n

@[simp] theorem mixed_zero : mixed {0} = 1 := by simpa using mixed_singleton 0

@[simp] theorem first_zero (N : ℕ) (hN : 0 < N) : first N hN {0} = 1 := by
  simpa [first] using atoms_singleton (firstGrid N hN) 0

theorem lintegral_mixed (f : ℝ → ℝ≥0∞) :
    (∫⁻ k, f k ∂mixed) = (∫⁻ k, f k) + ∑' n : ℤ, f n := by
  simp [mixed, atoms, lintegral_add_measure, lintegral_sum_measure]

section Bochner

variable {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}

theorem integrable_atoms_iff (g : ℤ ↪ ℝ) :
    Integrable f (atoms g) ↔ Summable (fun n : ℤ => ‖f (g n)‖) := by
  simp [atoms, integrable_sum_measure_iff, integrable_dirac]

theorem integrable_mixed_iff :
    Integrable f mixed ↔ Integrable f volume ∧ Summable (fun n : ℤ => ‖f n‖) := by
  rw [mixed, integrable_add_measure, integrable_atoms_iff]
  rfl

theorem integral_atoms [NormedSpace ℝ E] [CompleteSpace E] {g : ℤ ↪ ℝ}
    (hf : Integrable f (atoms g)) :
    (∫ k, f k ∂atoms g) = ∑' n : ℤ, f (g n) := by
  rw [atoms, integral_sum_measure hf]
  simp

theorem integral_mixed [NormedSpace ℝ E] [CompleteSpace E] (hf : Integrable f mixed) :
    (∫ k, f k ∂mixed) = (∫ k, f k) + ∑' n : ℤ, f n := by
  obtain ⟨hv, ha⟩ := integrable_add_measure.mp hf
  rw [mixed, integral_add_measure hv ha, integral_atoms ha]
  rfl

/-- Use the discrete coefficient at every integer, leaving the Lebesgue
density unchanged almost everywhere for dk. -/
def assemble (f : ℝ → E) (a : ℤ → E) (k : ℝ) : E := by
  classical
  exact if h : k ∈ range integers then a h.choose else f k

omit [NormedAddCommGroup E] in
@[simp] theorem assemble_int (f : ℝ → E) (a : ℤ → E) (n : ℤ) :
    assemble f a n = a n := by
  have h : (n : ℝ) ∈ range integers := ⟨n, rfl⟩
  rw [assemble, dite_eq_left h, integers.injective (show integers h.choose = integers n from h.choose_spec)]

omit [NormedAddCommGroup E] in
theorem assemble_ae (f : ℝ → E) (a : ℤ → E) : assemble f a =ᵐ[volume] f := by
  have h : ∀ᵐ k ∂(volume : Measure ℝ), k ∉ range integers := by
    exact (countable_range integers).ae_notMem volume
  filter_upwards [h] with k hk
  simp [assemble, hk]

theorem integrable_assemble_iff {a : ℤ → E} :
    Integrable (assemble f a) mixed ↔ Integrable f volume ∧ Summable (fun n => ‖a n‖) := by
  simp only [integrable_mixed_iff, assemble_int, integrable_congr (assemble_ae f a)]

theorem integral_assemble [NormedSpace ℝ E] [CompleteSpace E] {a : ℤ → E}
    (hf : Integrable f volume) (ha : Summable (fun n => ‖a n‖)) :
    (∫ k, assemble f a k ∂mixed) = (∫ k, f k) + ∑' n, a n := by
  rw [integral_mixed (integrable_assemble_iff.mpr ⟨hf, ha⟩), integral_congr_ae (assemble_ae f a)]
  simp

/-- A pure dk-density, as a density with respect to 𝔪. -/
def ofDensity (f : ℝ → E) : ℝ → E := assemble f 0

@[simp] theorem ofDensity_int (f : ℝ → E) (n : ℤ) : ofDensity f n = 0 := by
  simp [ofDensity]

@[simp] theorem integrable_ofDensity_iff :
    Integrable (ofDensity f) mixed ↔ Integrable f volume := by
  simp [ofDensity, integrable_assemble_iff]

theorem integral_ofDensity [NormedSpace ℝ E] [CompleteSpace E] (hf : Integrable f volume) :
    (∫ k, ofDensity f k ∂mixed) = ∫ k, f k := by
  simpa [ofDensity] using integral_assemble (a := 0) hf (by simp)

end Bochner

/-- Projection onto nonzero *output* frequencies. -/
def nonzero {E : Type*} [Zero E] (f : ℝ → E) : ℝ → E :=
  ({0}ᶜ : Set ℝ).indicator f

@[simp] theorem nonzero_zero {E : Type*} [Zero E] (f : ℝ → E) : nonzero f 0 = 0 := by
  simp [nonzero]

theorem nonzero_apply {E : Type*} [Zero E] (f : ℝ → E) {k : ℝ} (hk : k ≠ 0) :
    nonzero f k = f k := by
  simp [nonzero, hk]

theorem nonzero_eq_self_iff {E : Type*} [Zero E] (f : ℝ → E) :
    nonzero f = f ↔ f 0 = 0 := by
  constructor
  · intro h
    rw [← h, nonzero_zero]
  · intro h
    ext k
    by_cases hk : k = 0
    · simp [hk, h]
    exact nonzero_apply f hk

section Projection

variable {μ : Measure ℝ}

/-- Exact cost of projecting out the zero mode, for both kinds of strip. -/
theorem lintegral_zero_add_nonzero (hμ : μ {0} = 1) (f : ℝ → ℝ≥0∞) :
    f 0 + (∫⁻ k, nonzero f k ∂μ) = ∫⁻ k, f k ∂μ := by
  rw [nonzero, lintegral_indicator (measurableSet_singleton _).compl]
  simpa only [lintegral_singleton, hμ, mul_one] using
    lintegral_add_compl (μ := μ) f (measurableSet_singleton 0)

/-- The zero-output restriction in (5.19). The controls need only be
evaluated at nonzero frequencies, and their extension at zero is zero. -/
theorem lintegral_le_nonzero {f g : ℝ → ℝ≥0∞} (hf : f 0 = 0)
    (h : ∀ᵐ k ∂μ, k ≠ 0 → f k ≤ g k) :
    (∫⁻ k, f k ∂μ) ≤ ∫⁻ k, nonzero g k ∂μ := by
  apply lintegral_mono_ae
  filter_upwards [h] with k hk
  by_cases hk' : k = 0
  · simp [hk', hf]
  rw [nonzero_apply g hk']
  exact hk hk'

/-- The unit mass at zero multiplied by a Banach-space coefficient. -/
def spike {E : Type*} [Zero E] (v : E) : ℝ → E :=
  ({0} : Set ℝ).indicator (fun _ => v)

@[simp] theorem spike_zero {E : Type*} [Zero E] (v : E) : spike v 0 = v := by
  simp [spike]

theorem spike_ne {E : Type*} [Zero E] (v : E) {k : ℝ} (hk : k ≠ 0) :
    spike v k = 0 := by
  simp [spike, hk]

theorem integrable_spike {E : Type*} [NormedAddCommGroup E] (hμ : μ {0} = 1) (v : E) :
    Integrable (spike v) μ := by
  apply IntegrableOn.integrable_indicator _ (measurableSet_singleton 0)
  exact integrableOn_singleton (by simp) (by simp [hμ])

theorem integral_spike {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hμ : μ {0} = 1) (v : E) : (∫ k, spike v k ∂μ) = v := by
  rw [spike, integral_indicator (measurableSet_singleton 0), integral_singleton]
  simp [measureReal_def, hμ]

/-- The failure of the unrestricted estimate is independent of the
particular coefficients in its right-hand side. The atomic unit is
integrable, has norm mass one, and is zero at every nonzero frequency. -/
theorem zero_atom_counterexample (hμ : μ {0} = 1) :
    ∃ f : ℝ → ℝ≥0∞, (∀ k, k ≠ 0 → f k = 0) ∧
      (∫⁻ k, f k ∂μ) = 1 ∧ (∫⁻ k, nonzero f k ∂μ) = 0 := by
  refine ⟨spike 1, fun _ hk => spike_ne 1 hk, ?_, ?_⟩
  · rw [spike, lintegral_indicator_const (measurableSet_singleton 0), hμ, one_mul]
  · have h : nonzero (spike (1 : ℝ≥0∞)) = 0 := by
      ext k
      by_cases hk : k = 0
      · simp [hk]
      rw [nonzero_apply _ hk, spike_ne _ hk, Pi.zero_apply]
    rw [h]
    simp

/-- The zero-mode example for (5.19) has coefficient y at k=0.
The inverse Fourier formula gives f(x,y)=y for every x. -/
theorem zero_graph_inverse (hμ : μ {0} = 1) (x y : ℝ) :
    (∫ k, Complex.exp (Complex.I * k * x) * spike (y : ℂ) k ∂μ) = (y : ℂ) := by
  have h : (fun k : ℝ => Complex.exp (Complex.I * k * x) * spike (y : ℂ) k) =
      spike (y : ℂ) := by
    ext k
    by_cases hk : k = 0
    · simp [hk]
    simp [spike_ne _ hk]
  rw [h, integral_spike hμ]

/-- The vertical derivative of the same real coefficient is exactly the
atomic unit. Its contribution alone to any strictly positive weight at
zero gives positive mass, although all nonzero-mode estimates vanish. -/
theorem zero_graph_derivative (hμ : μ {0} = 1) (w : ℝ → ℝ) (y : ℝ) :
    (∫ k, w k * |deriv (fun t : ℝ => spike t k) y| ∂μ) = w 0 := by
  have h : (fun k => w k * |deriv (fun t : ℝ => spike t k) y|) = spike (w 0) := by
    ext k
    by_cases hk : k = 0
    · simp [hk]
    simp [spike_ne _ hk]
  rw [h, integral_spike hμ]

end Projection

/-- On either lattice, convolution of the horizontal zero mode with a
graph retains the graph's nonzero coefficients. In the composition of a
linear field Ψ(Y)=Y with Y+Z this is the contribution of ∂Y Ψ = 1. -/
theorem zero_input_convolution (z : ℤ → ℂ) (k : ℤ) :
    (∑' i : ℤ, z (k - i) * spike (1 : ℂ) i) = z k := by
  rw [tsum_eq_single 0]
  · simp
  · intro i hi
    have h : (i : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hi
    simp [spike_ne _ h]

/-- Erasing the input zero frequency instead would give zero even at
nonzero output frequencies. -/
theorem premature_projection (z : ℤ → ℂ) (k : ℤ) :
    (∑' i : ℤ, z (k - i) * nonzero (spike (1 : ℂ)) i) = 0 := by
  have h : ∀ i : ℤ, nonzero (spike (1 : ℂ)) i = 0 := by
    intro i
    by_cases hi : (i : ℝ) = 0
    · rw [hi, nonzero_zero]
    rw [nonzero_apply _ hi, spike_ne _ hi]
  simp [h]

end GsqgSingular.Horizontal.Mixed
