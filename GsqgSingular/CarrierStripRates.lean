/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripModes
public import GsqgSingular.LateGraphPrimitive

@[expose] public section

/-!
# Primitive, graph and velocity of each homogeneous shell

The mean of the potential is retained in the primitive, also when
the corresponding displacement coefficient vanishes.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open LateGraph
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1400000

variable {α ε ω μ l : ℝ} {m n p j : ℕ} {Z U : Coeff} {φ : ℝ → ℝ}
    {f : ℝ → ℂ} {c b : ℂ}

theorem shellJet_scalar (m : ℕ)
    (hZ : ∀ j k, Regular ε (Z j k)) (hU : ∀ j k, Regular ε (U j k))
    (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (he : ∀ k : ℤ, l = (k:ℝ) → ∀ y ∈ domain ε, c * Z j k y = b * U j k y) :
    c • shellJet m hZ j l = b • shellJet m hU j l := by
  obtain ⟨ha,hb⟩ := domain_geometry h₀ hε
  apply coord_zero_injective _ m ha hb
  refine ContinuousMap.ext fun y => ?_
  rw [← value_inside _ y.property,← value_inside _ y.property,
    value_smul,Pi.smul_apply,smul_eq_mul,shellJet_value,
    value_smul,Pi.smul_apply,smul_eq_mul,shellJet_value,
    harmonic,harmonic,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split
  · rename_i hk
    simpa only [Complex.ofReal_one,one_pow,one_mul] using he k hk y y.property
  · rw [mul_zero,mul_zero]

namespace Allowance
variable (P : LateGraph.Moving) (G : Capped.Grid) (K : ℝ) (m : ℕ)
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)
    (hω : 0 < ω) (hμ : 0 < μ)

include hω hμ

theorem shell_dx (hj : j ∈ Finset.Icc 1 p) (i : ℤ) :
    LateGraph.symbol (G.freq i) • Capped.coeff (shellPath P G K m (s.prim_regular H) j) i =
      Capped.coeff (shellPath P G K m s.regular j) i := by
  have hh : LateGraph.symbol (G.freq i) • shellJet m (s.prim_regular H) j (G.freq i) =
      (1:ℂ) • shellJet m s.regular j (G.freq i) := by
    refine shellJet_scalar m _ _ H.small H.upper ?_
    intro k hk y hy
    rw [LateGraph.symbol,hk,Complex.ofReal_intCast,mul_comm Complex.I,one_mul]
    exact primitive_coeff s H hω hμ hj k hy
  rw [one_smul] at hh
  refine ContinuousMap.ext fun t => ?_
  rw [smul_apply,shellPath_eq,shellPath_eq,smul_comm,hh]


theorem shell_deriv (hh : P.h = ω*μ) (hj : 1 ≤ j) (i : ℤ) :
    P.TimeDeriv (Capped.coeff (shellPath P G K m (s.prim_regular H) j) i)
      ((ω:ℂ) • Capped.coeff (shellPath P G K m (s.bundle_regular H) j) i) := by
  have h₁ : ((j*P.h:ℝ):ℂ) • shellJet m (s.prim_regular H) j (G.freq i) =
      (ω:ℂ) • shellJet m (s.bundle_regular H) j (G.freq i) := by
    refine shellJet_scalar m _ _ H.small H.upper ?_
    intro k _ y _
    rw [hh]
    exact primitive_rate (α := α) (ε := ε) (φ := φ) (p := p) (Z := Z) hω hμ hj k y
  intro t ht
  have h₂ : HasDerivAt P.r (P.h * P.r t) t := by
    refine ((((hasDerivAt_id' t).const_mul P.h).exp.const_mul P.r₀)).congr_deriv ?_
    unfold LateGraph.Moving.r Propagator.amplitude
    ring
  have h₃ : HasDerivAt (fun a => (P.r a:ℂ)^j) ((P.r t:ℂ)^j * ((j*P.h:ℝ):ℂ)) t := by
    refine (h₂.ofReal_comp.fun_pow j).congr_deriv ?_
    have hu : (P.r t:ℂ)^j = (P.r t:ℂ)^(j-1) * (P.r t:ℂ) := by
      rw [← pow_succ,Nat.sub_add_cancel hj]
    rw [hu]
    push_cast
    ring
  have h₄ := (h₃.smul_const (shellJet m (s.prim_regular H) j (G.freq i))).hasDerivWithinAt
    (s := Icc P.a 0)
  rw [mul_smul,h₁,smul_comm] at h₄
  rw [WeightedStep.extend_on _ ht,smul_apply,shellPath_eq]
  refine h₄.congr_of_mem ?_ ht
  intro t' ht'
  rw [WeightedStep.extend_on _ ht',shellPath_eq]

theorem shell_velocity (hh : P.h = ω*μ) (hj : 1 ≤ j) (i : ℤ) :
    P.TimeDeriv (Capped.coeff (shellPath P G K m (s.prim_regular H) j) i)
      (Capped.coeff ((ω:ℂ) • shellPath P G K m (s.bundle_regular H) j) i) := by
  rw [Capped.coeff_smul]
  exact shell_deriv P G K m s H hω hμ hh hj i

end Allowance
end GsqgSingular.Carrier.Lift
