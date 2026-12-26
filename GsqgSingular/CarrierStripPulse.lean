/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripAtom

@[expose] public section

/-!
# Jet-compatible paths and finite carrier sums
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {ε : ℝ} {ν : Measure ℝ} {Z : Coeff} {f : ℝ → ℂ}

variable (W : Weights T) (hν : Integers ν) (m : ℕ)
    (hZ : ∀ j k, Regular ε (Z j k)) (r : C(T, ℝ))

def jet (m : ℕ) (hf : Regular ε f) : Jet (domain ε) m := (hf m).choose

theorem jet_value (hf : Regular ε f) : value 0 (jet m hf) = f :=
  (hf m).choose_spec

theorem jet_norm (h₀ : 0 < ε) (hε : ε ≤ 1/10) (hf : Regular ε f) :
    ‖jet m hf‖ = size ε m f := by
  rw [← size_value h₀ hε, jet_value]

def pulse (j : ℕ) (hf : Regular ε f) : C(T, Jet (domain ε) m) where
  toFun t := (r t : ℂ)^j • jet m hf
  continuous_toFun := by fun_prop

omit [CompactSpace T] in
theorem pulse_value (j : ℕ) (hf : Regular ε f) (t : T) (y : ℝ) :
    value 0 (pulse m r j hf t) y = (r t : ℂ)^j * f y := by
  change value 0 ((r t : ℂ)^j • jet m hf) y = _
  rw [value_smul, jet_value, Pi.smul_apply, smul_eq_mul]

def shellWave (j : ℕ) : Strip W ν ε m :=
  ∑ k ∈ shell j, atom W hν k (pulse m r j (hZ j k))

def wave (p : ℕ) : Strip W ν ε m :=
  ∑ j ∈ Finset.Icc 1 p, shellWave W hν m hZ r j

/-- Formula on all frequencies, simultaneously for every time and label.
The zero value away from ℤ is needed when the measure also has a
continuous part. -/
def harmonic (Z : Coeff) (r : ℝ) (j : ℕ) (l y : ℝ) : ℂ :=
  ∑ k ∈ shell j, if l = (k:ℝ) then (r:ℂ)^j * Z j k y else 0

def profile (Z : Coeff) (r : ℝ) (p : ℕ) (l y : ℝ) : ℂ :=
  ∑ j ∈ Finset.Icc 1 p, harmonic Z r j l y

omit [CompactSpace T] in
theorem sum_at {ι : Type*} (s : Finset ι) (f : ι → C(T, Jet (domain ε) m)) (t : T) :
    (∑ i ∈ s, f i) t = ∑ i ∈ s, f i t :=
  map_sum (ContinuousMap.evalCLM ℂ t) f s

theorem coeff_shellWave (j : ℕ) :
    ∀ᵐ l ∂ν, ∀ (t : T) (y : domain ε),
      value 0 (coeff (shellWave W hν m hZ r j) l t) y = harmonic Z (r t) j l y := by
  have hc : ∀ᵐ l ∂ν, ∀ k : ℤ,
      coeff (atom W hν k (pulse m r j (hZ j k))) l = spike k (pulse m r j (hZ j k)) l :=
    ae_all_iff.mpr fun k => coeff_atom W hν k _
  unfold shellWave
  filter_upwards [hc, coeff_sum (shell j)
      (fun k => atom W hν k (pulse m r j (hZ j k)))] with l hl hs t y
  rw [hs, Finset.sum_apply, sum_at m, value_inside _ y.property]
  change coordCLM (domain ε) m 0 y _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hl k, spike_eq]
  split
  · exact (value_inside _ y.property).symm.trans (pulse_value _ _ _ _ _ _)
  · simp

theorem coeff_wave (p : ℕ) :
    ∀ᵐ l ∂ν, ∀ (t : T) (y : domain ε),
      value 0 (coeff (wave W hν m hZ r p) l t) y = profile Z (r t) p l y := by
  have hc := ae_all_iff.mpr (coeff_shellWave W hν m hZ r)
  unfold wave
  filter_upwards [hc, coeff_sum (Finset.Icc 1 p) (shellWave W hν m hZ r)] with l hl hs t y
  rw [hs, Finset.sum_apply, sum_at m, value_inside _ y.property]
  change coordCLM (domain ε) m 0 y _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => (value_inside _ y.property).symm.trans (hl j t y)

theorem sample_shellWave (j : ℕ) (t : T) (x : ℝ) (y : domain ε) :
    sample W ν m t x y (shellWave W hν m hZ r j) =
      (r t:ℂ)^j * ∑ k ∈ shell j, GraphKernel.phase (k*x) * Z j k y := by
  rw [shellWave, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sample_atom, pulse_value, mul_left_comm]

theorem wave_one :
    wave W hν m hZ r 1 = shellWave W hν m hZ r 1 := by
  simp [wave]

theorem harmonic_one (Z : Coeff) (b l y : ℝ) :
    harmonic Z b 1 l y =
      (if l = 1 then (b:ℂ) * Z 1 1 y else 0) +
      (if l = -1 then (b:ℂ) * Z 1 (-1) y else 0) := by
  have he : shell 1 = {1,-1} := by
    ext k
    rw [mem_shell, abs_le, Finset.mem_insert, Finset.mem_singleton]
    unfold Int.ModEq
    omega
  simp [harmonic, he]

theorem coeff_one :
    ∀ᵐ l ∂ν, ∀ (t : T) (y : domain ε),
      value 0 (coeff (wave W hν m hZ r 1) l t) y =
        (if l = 1 then (r t:ℂ) * Z 1 1 y else 0) +
        (if l = -1 then (r t:ℂ) * Z 1 (-1) y else 0) := by
  rw [wave_one]
  filter_upwards [coeff_shellWave W hν m hZ r 1] with l hl t y
  rw [hl, harmonic_one]

theorem coeff_first (N : ℕ) (hN : 0 < N) (i : ℤ) (t : T) (y : domain ε) :
    value 0 (coeff (wave W (first N hN) m hZ r 1) ((i:ℝ)/N) t) y =
      (if i = N then (r t:ℂ) * Z 1 1 y else 0) +
      (if i = -(N:ℤ) then (r t:ℂ) * Z 1 (-1) y else 0) := by
  have hv := Mixed.ae_atoms_iff (g := Mixed.firstGrid N hN) |>.mp
    (coeff_one W (first N hN) m hZ r) i t y
  have h₁ : (i:ℝ)/N = 1 ↔ i = N := by
    rw [div_eq_iff (by positivity : (N:ℝ) ≠ 0), one_mul]
    exact_mod_cast Iff.rfl
  have h₂ : (i:ℝ)/N = -1 ↔ i = -(N:ℤ) := by
    rw [div_eq_iff (by positivity : (N:ℝ) ≠ 0), neg_one_mul]
    exact_mod_cast Iff.rfl
  simpa only [Mixed.firstGrid_apply, h₁, h₂] using hv

end GsqgSingular.Carrier.Lift
