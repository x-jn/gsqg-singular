/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripAtom
public import GsqgSingular.Horizontal.LatticeInverse
public import GsqgSingular.Horizontal.LatticeEquiv

@[expose] public section

/-!
# Two uniqueness principles for point observations

A periodic inversion recovers the lattice coefficients. The mixed
case uses injectivity of the Fourier transform on finite measures.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

set_option synthInstance.maxSize 512

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] {W : Weights T}
    {ν : Measure ℝ} {ε : ℝ} {m N : ℕ} {hN : 0 < N}

def Separates (W : Weights T) (ν : Measure ℝ) (ε : ℝ) (m : ℕ) : Prop :=
  ∀ u v : Strip W ν ε m, (∀ t x (y : domain ε),
    sample W ν m t x y u = sample W ν m t x y v) → u = v

theorem observations_determine_synth (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (u v : Strip W ν ε m) (he : ∀ t x (y : domain ε),
      sample W ν m t x y u = sample W ν m t x y v) :
    StarProduct.synth ν (coeff u) = StarProduct.synth ν (coeff v) := by
  funext x
  apply ContinuousMap.ext
  intro t
  obtain ⟨hp,hd⟩ := domain_geometry h₀ hε
  apply coord_zero_injective (domain ε) m hp hd
  exact ContinuousMap.ext fun y => he t x y

theorem separates_mixed (W : Weights T) (m : ℕ) (h₀ : 0 < ε) (hε : ε ≤ 1/10) :
    Separates W Mixed.mixed ε m := by
  intro u v he
  exact eq_of_coeff_ae (StarProduct.synth_injective_ae (finite_coeff u).integrable
    (finite_coeff v).integrable (observations_determine_synth h₀ hε u v he))

theorem separates_grid (W : Weights T) (m : ℕ) (G : Capped.Grid)
    (h₀ : 0 < ε) (hε : ε ≤ 1/10) : Separates W G.measure ε m := by
  intro u v he
  let e := Capped.firstIso G W (domain ε) m
  have h := observations_determine_synth h₀ hε u v he
  apply e.symm.injective
  apply Capped.ext_synth
  intro x t
  rw [← Capped.synth_firstIso, ← Capped.synth_firstIso]
  change StarProduct.synth G.measure (coeff (e (e.symm u))) x t =
    StarProduct.synth G.measure (coeff (e (e.symm v))) x t
  rw [e.apply_symm_apply, e.apply_symm_apply, h]

theorem separates_first (W : Weights T) (m : ℕ) (hN : 0 < N)
    (h₀ : 0 < ε) (hε : ε ≤ 1/10) :
    Separates W (Mixed.first N hN) ε m :=
  separates_grid W m ⟨N,hN⟩ h₀ hε

end GsqgSingular.Carrier.Lift
