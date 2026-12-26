/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripParity

@[expose] public section

/-!
# Reading frequencies, limits and symmetries on the first lattice

The chosen representative agrees at every grid point. No factor N
is introduced by reading a path at a grid frequency.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {ε : ℝ} {m N : ℕ} {hN : 0 < N} {W : Weights T}
    {Z : Coeff} {σ : ℂ}

theorem first_ae {P : ℝ → Prop} :
    (∀ᵐ l ∂Mixed.first N hN, P l) ↔ ∀ i : ℤ, P ((i:ℝ)/N) := Mixed.ae_atoms_iff

theorem first_mass (u : Strip W (Mixed.first N hN) ε m) :
    HasSum (fun i : ℤ => W.envelope ((i:ℝ)/N) (coeff u ((i:ℝ)/N))) ‖u‖ := by
  have hev := (finite_coeff u).envelope
  have hs := (Mixed.integrable_atoms_iff _).mp hev
  change Summable (fun i : ℤ => ‖W.envelope ((i:ℝ)/N) (coeff u ((i:ℝ)/N))‖) at hs
  simp only [Real.norm_of_nonneg (W.envelope_nonneg _ _)] at hs
  have he := (finite_coeff u).mass_eq
  rw [mass_coeff, ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _)
    (integral_nonneg (fun _ => W.envelope_nonneg _ _))] at he
  exact hs.hasSum_iff.mpr (he.trans (Mixed.integral_atoms hev)).symm

theorem first_coeff_le (u : Strip W (Mixed.first N hN) ε m) (i : ℤ) :
    ‖coeff u ((i:ℝ)/N)‖ ≤ W.bound * ‖u‖ := by
  refine (W.norm_le_envelope ((i:ℝ)/N) _).trans (mul_le_mul_of_nonneg_left ?_ W.bound_pos.le)
  exact ((first_mass u).summable.le_tsum i (fun _ _ => W.envelope_nonneg _ _)).trans_eq
    (first_mass u).tsum_eq

/-- Bounded recovery of the complete curve at a grid point. -/
def atIndex (W : Weights T) (hN : 0 < N) (ε : ℝ) (m : ℕ) (i : ℤ) :
    Strip W (Mixed.first N hN) ε m →L[ℂ] C(T, Jet (domain ε) m) :=
  LinearMap.mkContinuous
    { toFun u := coeff u ((i:ℝ)/N)
      map_add' u v := first_ae.mp (coeff_add u v) i
      map_smul' c u := first_ae.mp (coeff_smul c u) i }
    W.bound (fun u => first_coeff_le u i)

def indexValue (W : Weights T) (hN : 0 < N) (m : ℕ) (i : ℤ) (t : T) (y : domain ε) :
    Strip W (Mixed.first N hN) ε m →L[ℂ] ℂ :=
  (coordCLM (domain ε) m 0 y).comp
    ((ContinuousMap.evalCLM ℂ t).comp (atIndex W hN ε m i))

theorem indexValue_eq (u : Strip W (Mixed.first N hN) ε m) (i : ℤ)
    (t : T) (y : domain ε) :
    indexValue W hN m i t y u = value 0 (coeff u ((i:ℝ)/N) t) y := by
  rw [value_inside _ y.property]
  rfl

theorem indexValue_neg (u : Strip W (Mixed.first N hN) ε m) (i : ℤ)
    (t : T) (y : domain ε) :
    indexValue W hN m (-i) t y u = value 0 (coeff u (-((i:ℝ)/N)) t) y := by
  rw [indexValue_eq, Int.cast_neg, neg_div]

theorem hermitian_iff {u : Strip W (Mixed.first N hN) ε m} :
    KernelData.Hermitian u ↔ ∀ (i : ℤ) (t : T) (y : domain ε),
      indexValue W hN m (-i) t y u = conj (indexValue W hN m i t y u) := by
  rw [KernelData.Hermitian, first_ae]
  simp_rw [indexValue_neg, indexValue_eq]

def reflectY (y : domain ε) : domain ε := ⟨-y, neg_mem_domain.mpr y.property⟩

theorem reflected_iff {u : Strip W (Mixed.first N hN) ε m} :
    Reflected σ u ↔ ∀ (i : ℤ) (t : T) (y : domain ε),
      indexValue W hN m (-i) t (reflectY y) u = σ * indexValue W hN m i t y u := by
  rw [Reflected, first_ae]
  simp_rw [indexValue_neg, indexValue_eq]
  rfl

variable {ι : Type*} {u : ι → Strip W (Mixed.first N hN) ε m}
    {v : Strip W (Mixed.first N hN) ε m}

theorem hermitian_sum (h : HasSum u v) (hu : ∀ j, KernelData.Hermitian (u j)) :
    KernelData.Hermitian v := by
  apply hermitian_iff.mpr
  intro i t y
  have h₁ := (indexValue W hN m (-i) t y).hasSum h
  have h₂ := ((indexValue W hN m i t y).hasSum h).map
    (starRingEnd ℂ) Complex.continuous_conj
  exact h₁.unique (h₂.congr_fun fun j => hermitian_iff.mp (hu j) i t y)

theorem reflected_sum (h : HasSum u v) (hu : ∀ j, Reflected σ (u j)) :
    Reflected σ v := by
  apply reflected_iff.mpr
  intro i t y
  have h₁ := (indexValue W hN m (-i) t (reflectY y)).hasSum h
  have h₂ := ((indexValue W hN m i t y).hasSum h).mul_left σ
  exact h₁.unique (h₂.congr_fun fun j => reflected_iff.mp (hu j) i t y)

end GsqgSingular.Carrier.Lift
