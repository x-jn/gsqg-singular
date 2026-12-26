/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierPrincipalTime
public import GsqgSingular.LateGraphOperator

@[expose] public section

/-!
# The uncut linear graph operator on the moving principal mode

Both signs obey the equation with the instantaneous wave number.
At zero all three coefficients vanish.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
namespace GsqgSingular.Carrier.Principal
open Set Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateGraph Propagator
open scoped ComplexConjugate ENNReal

variable {m : ℕ} {α ε Q : ℝ} {φ : ℝ → ℝ} {P : Moving}

variable (h₀ : 0 < ε) (hε : ε ≤ 1/10) (G : Grid) (K : ℝ)
    (S : Moving.Stretch P) (w : StripProfile α ε φ)
    (hm : 0 < m) (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
    (B : C(P.Time,ℝ)) (U : C(P.Time, Jet (domain ε) m))

theorem rate_coefficient (j : ℤ) (t : P.Time) :
    coeff (ell G (ENNReal.ofReal K) P.W h₀ hε (rate w S.lam B U)) j t =
      w.generatorCLM m (S.lam t * G.freq j) (B t)
        (coeff (ell G (ENNReal.ofReal K) P.W h₀ hε U) j t) := by
  by_cases hj : j = (G.N:ℤ)
  · subst j
    rw [coeff_positive, coeff_positive, freq_one, mul_one, rate_apply]
  by_cases hj' : j = -(G.N:ℤ)
  · subst j
    rw [coeff_negative, coeff_negative, Grid.freq_neg, freq_one, mul_neg, mul_one,
      dual_apply, dual_apply, rate_apply, mirror, mirror, WeightedStep.generator_bar]

  rw [coeff_else h₀ hε G _ _ _ hj hj', coeff_else h₀ hε G _ _ _ hj hj']
  change (0 : Jet (domain ε) m) = w.generatorCLM m _ _ 0
  exact (map_zero _).symm

theorem derivative_coefficient (j : ℤ) (t : P.Time) :
    coeff (primitive G (ENNReal.ofReal K) P.W h₀ hε (rate w S.lam B U)) j t =
      (S.lam t:ℂ) • coeff ((S.full w hm hp B).act G K
        (ell G (ENNReal.ofReal K) P.W h₀ hε U)) j t := by
  rw [Moving.Diagonal.coefficient]
  by_cases hj : j = 0
  · have hn := G.positive
    have hp' : j ≠ (G.N:ℤ) := by omega
    have hn' : j ≠ -(G.N:ℤ) := by omega
    rw [primitive, coeff_else h₀ hε G _ _ _ hp' hn', coeff_else h₀ hε G _ _ _ hp' hn',
      map_zero]
    change (0 : Jet (domain ε) m) = (S.lam t:ℂ) • (0 : Jet (domain ε) m)
    exact (smul_zero _).symm
  have hs := symbol_ne (freq_ne G hj)
  have he : LateGraph.symbol (G.freq j) * (S.lam t:ℂ) = LateGraph.symbol (S.lam t * G.freq j) := by
    simp only [LateGraph.symbol, Complex.ofReal_mul]
    ring
  have hd := DFunLike.congr_fun
    (symbol_primitive h₀ hε G (ENNReal.ofReal K) P.W (rate w S.lam B U) j) t
  rw [smul_apply, rate_coefficient h₀ hε G K S w B U,
    ← S.generator w hm hp B (G.freq j)
      (coeff (ell G (ENNReal.ofReal K) P.W h₀ hε U) j) t,
    ← he, mul_smul] at hd

  have h := congrArg (fun z : Jet (domain ε) m => (LateGraph.symbol (G.freq j))⁻¹ • z) hd
  simpa only [inv_smul_smul₀ hs] using h

theorem primitive_velocity (j : ℤ) (t : P.Time) :
    (S.lam t:ℂ)⁻¹ • coeff
      (primitive G (ENNReal.ofReal K) P.W h₀ hε (rate w S.lam B U)) j t =
    coeff ((S.full w hm hp B).act G K (ell G (ENNReal.ofReal K) P.W h₀ hε U)) j t := by
  have hlam : (S.lam t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (S.pos t).ne'
  rw [derivative_coefficient h₀ hε G K S w hm hp B U, inv_smul_smul₀ hlam]

end GsqgSingular.Carrier.Principal
