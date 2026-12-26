/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripPhysical
public import GsqgSingular.CarrierStripMoving
public import GsqgSingular.GraphLevelResponseSelection

@[expose] public section

/-!
# Spectral support and zero mean of the strip displacement

The projection is applied to the displacement alone. The primitive need
not have mean zero.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {α ε ω μ : ℝ} {ν : Measure ℝ} {W : Weights T} {m p N : ℕ} {Z : Coeff}
    {φ : ℝ → ℝ} {f : ℝ → ℂ}

theorem absent (l : ℝ) (d : ℕ)
    (hs : ∀ j ∈ Finset.Icc 1 d, ∀ k ∈ shell j, l = (k:ℝ) → Z j k = 0)
    (b y : ℝ) : profile Z b d l y = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  apply Finset.sum_eq_zero
  intro k hk
  split
  · rename_i h
    rw [hs j hj k hk h, Pi.zero_apply, mul_zero]
  · rfl

omit [CompactSpace T] in
theorem zero_of_values (h₀ : 0 < ε) (hε : ε ≤ 1/10) (u : C(T, Jet (domain ε) m))
    (h : ∀ (t : T) (y : domain ε), value 0 (u t) y = 0) : u = 0 := by
  apply ContinuousMap.ext
  intro t
  obtain ⟨hp,hu⟩ := domain_geometry h₀ hε
  apply coord_zero_injective _ _ hp hu
  apply ContinuousMap.ext
  intro y
  have hy := h t y
  rw [value_inside _ y.property] at hy
  simpa using hy

theorem projected (W : Weights T) (hν : Integers ν) (m : ℕ)
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)
    (res : Resolves α ε ω μ φ) (r : C(T, ℝ)) (d : ℕ) :
    GraphLevel.ErrorMode.project (wave W hν m s.regular r d) = wave W hν m s.regular r d := by
  apply eq_of_coeff_ae
  filter_upwards [GraphLevel.ErrorMode.project_coeff (wave W hν m s.regular r d),
    coeff_wave W hν m s.regular r d] with l hp hv
  rw [hp]
  by_cases h : l = 0
  · subst l
    rw [Mixed.nonzero_zero]
    symm
    apply zero_of_values H.small H.upper
    intro t y
    rw [hv t y]
    apply absent
    intro j _ k _ hk
    have hk' : k = 0 := by exact_mod_cast hk.symm
    rw [hk',s.mean H res]
  · exact Mixed.nonzero_apply _ h

theorem projected_tail (W : Weights T) (hν : Integers ν) (m : ℕ)
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)
    (res : Resolves α ε ω μ φ) (r : C(T, ℝ)) :
    GraphLevel.ErrorMode.project (tail W hν m s.regular r p) = tail W hν m s.regular r p := by
  rw [tail,GraphLevel.ErrorMode.project_sub,projected W hν m s H res,
    projected W hν m s H res]

theorem support (W : Weights T) (hν : Integers ν) (m : ℕ)
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)
    (res : Resolves α ε ω μ φ) (r : C(T, ℝ)) (d : ℕ) :
    ∀ᵐ l ∂ν, coeff (wave W hν m s.regular r d) l ≠ 0 →
      ∃ k : ℤ, l = k ∧ k ≠ 0 ∧ |k| ≤ (d:ℤ) := by
  filter_upwards [coeff_wave W hν m s.regular r d] with l hv
  intro h
  by_contra hn
  apply h
  apply zero_of_values H.small H.upper
  intro t y
  rw [hv t y]
  apply absent
  intro j hj k hk hl
  by_cases h₀ : k = 0
  · rw [h₀,s.mean H res]
  exact (hn ⟨k,hl,h₀,(mem_shell.mp hk).1.trans
    (Int.ofNat_le.mpr (Finset.mem_Icc.mp hj).2)⟩).elim

end GsqgSingular.Carrier.Lift
