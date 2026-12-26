/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripPulse

@[expose] public section

/-!
# Conjugation and central reflection on a carrier shell
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {ε : ℝ} {m : ℕ} {ν : Measure ℝ} {W : Weights T} {Z : Coeff}

/-- Central reflection with multiplier σ. At σ = -1 this is an odd graph,
and at σ = 1 this is an even potential. -/
def Reflected (σ : ℂ) (u : Strip W ν ε m) : Prop :=
  ∀ᵐ l ∂ν, ∀ (t : T) (y : domain ε),
    value 0 (coeff u (-l) t) (-y) = σ * value 0 (coeff u l t) y

theorem reflect_ae [ν.IsNegInvariant] {P : ℝ → Prop} (h : ∀ᵐ x ∂ν, P x) :
    ∀ᵐ x ∂ν, P (-x) :=
  (Measure.measurePreserving_neg ν).quasiMeasurePreserving.ae h

theorem harmonic_neg (Z : Coeff) (b : ℝ) (j : ℕ) (l y : ℝ) :
    harmonic Z b j (-l) y =
    ∑ k ∈ shell j, if l = (k:ℝ) then (b:ℂ)^j * Z j (-k) y else 0 := by
  refine Finset.sum_bij' (fun k _ => -k) (fun k _ => -k)
    (fun _ h => shell_neg.mpr h) (fun _ h => shell_neg.mpr h)
    (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) ?_
  intro k _
  simp only [Int.cast_neg, neg_neg, neg_eq_iff_eq_neg]

theorem harmonic_conj {j : ℕ} (hs : ∀ k y, Z j (-k) y = conj (Z j k y))
    (b l y : ℝ) : harmonic Z b j (-l) y = conj (harmonic Z b j l y) := by
  rw [harmonic_neg, harmonic, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split <;> simp [hs k y]

theorem harmonic_reflect {j : ℕ} {σ : ℂ}
    (hs : ∀ (k : ℤ) (y : ℝ), Z j (-k) (-y) = σ * Z j k y)
    (b l y : ℝ) : harmonic Z b j (-l) (-y) = σ * harmonic Z b j l y := by
  rw [harmonic_neg, harmonic, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split
  · rw [hs k y, mul_left_comm]
  · rw [mul_zero]

theorem profile_conj (hs : ∀ j k y, Z j (-k) y = conj (Z j k y))
    (p : ℕ) (b l y : ℝ) : profile Z b p (-l) y = conj (profile Z b p l y) := by
  rw [profile, profile, map_sum]
  exact Finset.sum_congr rfl fun j _ => harmonic_conj (hs j) b l y

theorem profile_reflect {σ : ℂ}
    (hs : ∀ j (k : ℤ) (y : ℝ), Z j (-k) (-y) = σ * Z j k y)
    (p : ℕ) (b l y : ℝ) : profile Z b p (-l) (-y) = σ * profile Z b p l y := by
  rw [profile, profile, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => harmonic_reflect (hs j) b l y

variable (V : Weights T) (hν : Integers ν) (M : ℕ)
    (hZ : ∀ j k, Regular ε (Z j k)) (r : C(T, ℝ)) [ν.IsNegInvariant]

theorem hermitian_wave (hs : ∀ j k y, Z j (-k) y = conj (Z j k y)) (p : ℕ) :
    KernelData.Hermitian (wave V hν M hZ r p) := by
  have h := coeff_wave V hν M hZ r p
  filter_upwards [h, reflect_ae h] with l ha hb t y
  rw [ha t y, hb t y, profile_conj hs]

theorem reflected_wave {σ : ℂ} (hs : ∀ j k y, Z j (-k) (-y) = σ * Z j k y) (p : ℕ) :
    Reflected σ (wave V hν M hZ r p) := by
  have h := coeff_wave V hν M hZ r p
  filter_upwards [h, reflect_ae h] with l ha hb t y
  let z : domain ε := ⟨-y, neg_mem_domain.mpr y.property⟩
  rw [ha t y, hb t z]
  exact profile_reflect hs p _ _ _

theorem hermitian_shellWave {j : ℕ} (hs : ∀ k y, Z j (-k) y = conj (Z j k y)) :
    KernelData.Hermitian (shellWave V hν M hZ r j) := by
  have h := coeff_shellWave V hν M hZ r j
  filter_upwards [h, reflect_ae h] with l ha hb t y
  rw [ha t y, hb t y, harmonic_conj hs]

theorem reflected_shellWave {σ : ℂ} {j : ℕ}
    (hs : ∀ k y, Z j (-k) (-y) = σ * Z j k y) :
    Reflected σ (shellWave V hν M hZ r j) := by
  have h := coeff_shellWave V hν M hZ r j
  filter_upwards [h, reflect_ae h] with l ha hb t y
  let z : domain ε := ⟨-y, neg_mem_domain.mpr y.property⟩
  rw [ha t y, hb t z]
  exact harmonic_reflect hs _ _ _

end GsqgSingular.Carrier.Lift
