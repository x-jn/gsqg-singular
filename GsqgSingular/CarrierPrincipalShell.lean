/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierPrincipalClock
public import GsqgSingular.CarrierStripModes

@[expose] public section

/-!
# Identification of the reference mode with the first nonlinear shell
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
namespace GsqgSingular.Carrier.Principal
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph
open scoped ComplexConjugate ENNReal

variable {α ε ω μ : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℂ} {p m : ℕ}
    {Z : Coeff} {u : Jet (domain ε) m}
    (P : Moving) (G : Grid) (K : ℝ)
    (h₀ : 0 < ε) (hε : ε ≤ 1/10)

theorem reference_value (u : Jet (domain ε) m) (t : P.Time) (y : domain ε) :
    value 0 (reference P u t) y = (P.r t:ℂ) * value 0 u y := by
  rw [reference_apply, value_inside _ y.property, value_inside _ y.property,
    ← Complex.real_smul]
  exact map_smul ((coordCLM (domain ε) m 0 y).restrictScalars ℝ) _ _

theorem reference_shell (s : Solution α ε ω μ φ f p Z) (hu : value 0 u = Z 1 1) :
    ell G (ENNReal.ofReal K) P.W h₀ hε (reference P u) =
      Lift.Allowance.shellPath P G K m s.regular 1 := by
  apply Capped.ext
  intro i
  refine ContinuousMap.ext fun t => ?_
  apply coord_zero_injective _ m (domain_geometry h₀ hε).1 (domain_geometry h₀ hε).2

  refine ContinuousMap.ext fun y => ?_
  rw [← value_inside _ y.property, ← value_inside _ y.property,
    Lift.Allowance.shellPath_entry, Lift.harmonic_one]
  by_cases hp : i = (G.N:ℤ)
  · subst i
    rw [coeff_positive, reference_value, hu, freq_one]
    norm_num
  by_cases hn : i = -(G.N:ℤ)
  · subst i
    have hneg : Z 1 (-1) y = conj (Z 1 1 y) := by
      norm_num [s.first, seed]
    rw [coeff_negative, dual_apply, mirror_value]
    change conj (value 0 (reference P u t) y) = _
    rw [reference_value, hu, Grid.freq_neg,
      freq_one, hneg, map_mul, Complex.conj_ofReal]
    norm_num
  have he : G.freq i ≠ 1 := fun hi => hp (G.freq_injective (hi.trans (freq_one G).symm))
  have he' : G.freq i ≠ -1 := fun hi => hn (G.freq_injective (by
    rw [Grid.freq_neg, freq_one, hi]))
  rw [coeff_else h₀ hε G _ _ _ hp hn, ite_eq_right he, ite_eq_right he']
  simp [value_zero]

theorem first_error (s : Solution α ε ω μ φ f p Z) (hu : value 0 u = Z 1 1)
    {i : ℕ} {R : ℝ} {U : C(P.Time, Jet (domain ε) m)}
    (h : InTime P i u U) (hf : P.f ≤ R) :
    P.sliceMass P.J (ell G (ENNReal.ofReal K) P.W h₀ hε U -
      Lift.Allowance.shellPath P G K m s.regular 1) ≤
      2 * Real.exp R * 2^m * P.Q^(-(1/4):ℝ) := by
  rw [← reference_shell P G K h₀ hε s hu]
  exact h.late_error h₀ hε G K hf

end GsqgSingular.Carrier.Principal
