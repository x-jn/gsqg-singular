/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierPotential
public import GsqgSingular.Horizontal.Reality

@[expose] public section

/-!
# Integer harmonics in the strip spaces

A harmonic of the carrier has mass one on both frequency measures.
The first lattice embeds it at index N k. Its norm is exactly the path
envelope, independently of the lattice spacing.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

def Integers (ν : Measure ℝ) : Prop := ∀ k : ℤ, ν {(k:ℝ)} = 1

theorem first_index (N : ℕ) (hN : 0 < N) (k : ℤ) :
    Mixed.firstGrid N hN (k*N) = (k:ℝ) := by
  rw [Mixed.firstGrid_apply, Int.cast_mul, Int.cast_natCast,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hN.ne')]

theorem first (N : ℕ) (hN : 0 < N) : Integers (Mixed.first N hN) := by
  intro k
  rw [Mixed.first, ← first_index N hN k, Mixed.atoms_singleton]

theorem mixed : Integers Mixed.mixed := by
  intro k
  rw [Mixed.mixed, add_apply, Real.volume_singleton, zero_add]
  exact Mixed.atoms_singleton Mixed.integers k

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
  {ε : ℝ} {m : ℕ} {ν : Measure ℝ} {W : Weights T}

def spike {E : Type*} [Zero E] (k : ℤ) (u : E) : ℝ → E :=
  ({(k:ℝ)} : Set ℝ).indicator fun _ => u

theorem spike_eq {E : Type*} [Zero E] (k : ℤ) (u : E) (l : ℝ) :
    spike k u l = if l = k then u else 0 := by
  simp only [spike, indicator, mem_singleton_iff]

theorem integral_spike {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hν : Integers ν) (k : ℤ) (u : E) :
    (∫ l, spike k u l ∂ν) = u := by
  rw [spike, integral_indicator (measurableSet_singleton _), integral_singleton]
  simp [measureReal_def, hν k]

theorem spike_integrable {E : Type*} [NormedAddCommGroup E]
    (hν : Integers ν) (k : ℤ) (u : E) : Integrable (spike k u) ν := by
  apply IntegrableOn.integrable_indicator _ (measurableSet_singleton _)
  exact integrableOn_singleton (by simp) (by simp [hν k])

theorem envelope_zero (W : Weights T) (k : ℝ) :
    W.envelope k (0 : C(T, Jet (domain ε) m)) = 0 := by
  simp [envelope]

theorem envelope_spike (W : Weights T) (k : ℤ) (u : C(T, Jet (domain ε) m)) :
    (fun l => W.envelope l (spike k u l)) = spike k (W.envelope k u) := by
  funext l
  by_cases hl : l = (k:ℝ) <;> simp [spike_eq, hl, envelope_zero]

theorem spike_finite (W : Weights T) (hν : Integers ν) (k : ℤ)
    (u : C(T, Jet (domain ε) m)) : W.Finite ν (spike k u) := by
  apply (Weights.finite_iff (spike_integrable hν k u).aestronglyMeasurable).mpr
  rw [envelope_spike]
  exact spike_integrable hν _ _

def atom (W : Weights T) (hν : Integers ν) (k : ℤ)
    (u : C(T, Jet (domain ε) m)) : Strip W ν ε m :=
  (spike_finite W hν k u).toSpace

theorem coeff_atom (W : Weights T) (hν : Integers ν) (k : ℤ)
    (u : C(T, Jet (domain ε) m)) :
    coeff (atom W hν k u) =ᵐ[ν] spike k u :=
  coeff_toSpace (spike_finite W hν k u)

theorem norm_atom (W : Weights T) (hν : Integers ν) (k : ℤ)
    (u : C(T, Jet (domain ε) m)) :
    ‖atom W hν k u‖ = W.envelope k u := by
  have he := (norm_toSpace (spike_finite W hν k u)).trans (spike_finite W hν k u).mass_eq
  rw [envelope_spike, integral_spike hν,
    ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) (W.envelope_nonneg _ _)] at he
  exact he

theorem synth_atom (W : Weights T) (hν : Integers ν) (k : ℤ)
    (u : C(T, Jet (domain ε) m)) (x : ℝ) :
    StarProduct.synth ν (coeff (atom W hν k u)) x = GraphKernel.phase (k*x) • u := by
  rw [Horizontal.synth_congr (coeff_atom W hν k u) x, StarProduct.synth]
  refine Eq.trans ?_ (integral_spike hν k (GraphKernel.phase (k*x) • u))
  apply integral_congr_ae
  refine ae_of_all _ fun l => ?_
  by_cases hl : l = (k:ℝ) <;> simp [spike_eq, hl, GraphKernel.phase]

theorem coeff_zero :
    coeff (0 : Strip W ν ε m) =ᵐ[ν] 0 := by
  filter_upwards [coeff_sub (0 : Strip W ν ε m) 0] with l hl
  rw [sub_zero, Pi.sub_apply, sub_self] at hl
  exact hl

theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → Strip W ν ε m) :
    coeff (∑ i ∈ s, f i) =ᵐ[ν] ∑ i ∈ s, coeff (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (coeff_zero (W := W) (ν := ν) (ε := ε) (m := m))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coeff_add _ _).trans ((Filter.EventuallyEq.rfl).add ih)

/-- Read the displacement, or its complex potential, at a point. -/
def sample (W : Weights T) (ν : Measure ℝ) (m : ℕ) (t : T)
    (x : ℝ) (y : domain ε) : Strip W ν ε m →L[ℂ] ℂ :=
  (coordCLM (domain ε) m 0 y).comp (W.synthCLM ν (domain ε) m t x)

theorem sample_eq (u : Strip W ν ε m) (t : T) (x : ℝ) (y : domain ε) :
    sample W ν m t x y u = value 0 (StarProduct.synth ν (coeff u) x t) y := by
  rw [value_inside _ y.property]
  rfl

theorem sample_atom (W : Weights T) (hν : Integers ν) (k : ℤ)
    (u : C(T, Jet (domain ε) m)) (t : T) (x : ℝ) (y : domain ε) :
    sample W ν m t x y (atom W hν k u) =
      GraphKernel.phase (k*x) * value 0 (u t) y := by
  rw [sample_eq, synth_atom, smul_apply, value_smul, Pi.smul_apply, smul_eq_mul]

end GsqgSingular.Carrier.Lift
