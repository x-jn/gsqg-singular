/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierRigidity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# The zero harmonic is forced by the physical identity

A comparison polynomial may contain a mean on every even shell.
Integrating the classical equation over one horizontal period removes
the flux, and separating powers of the amplitude removes every mean.
We first prove this for an arbitrary differentiable periodic flux.
-/

noncomputable section
namespace GsqgSingular.Carrier
open Finset GraphKernel Horizontal Horizontal.VerticalJet MeasureTheory
open scoped ComplexConjugate Real

variable {α ε ω μ y r₀ r : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℂ} {p j : ℕ}
    {Z V : Coeff}

private def cycle : Capped.Grid := ⟨1,by decide⟩

private theorem cycle_period : cycle.period = 2*π := by
  simp [Capped.Grid.period,cycle]

private theorem shell_integral (Z : Coeff) (j : ℕ) (y : ℝ)
    (hz : 0 ∉ shell j → Z j 0 = 0) :
    (∫ x in cycle.cell, synth Z j x y) = (cycle.period:ℂ) * Z j 0 y := by
  have he (k : ℤ) (x : ℝ) : phase (k*x) = Capped.phase cycle k x := by
    simp [phase,Capped.phase,cycle,Capped.Grid.freq]
  simp_rw [synth,he]
  rw [integral_finsetSum]
  · by_cases hh : 0 ∈ shell j
    · rw [sum_eq_single_of_mem 0 hh,integral_mul_const,Capped.integral_phase_zero]
      intro k _ hk
      rw [integral_mul_const,Capped.integral_phase_ne_zero _ hk,zero_mul]
    rw [hz hh,Pi.zero_apply,mul_zero]
    refine sum_eq_zero fun k hk => ?_
    have h : k ≠ 0 := by rintro rfl; exact hh hk
    rw [integral_mul_const,Capped.integral_phase_ne_zero _ h,zero_mul]
  intro k _
  have hc : Continuous (fun x => Capped.phase cycle k x * Z j k y) := by
    unfold Capped.phase
    fun_prop
  exact hc.continuousOn.integrableOn_compact isCompact_Icc

private theorem integral_zero {W : ℝ → ℂ} {D : ℝ → ℂ}
    (hW : Function.Periodic W (2*π)) (hD : Continuous D)
    (hd : ∀ x, HasDerivAt W (D x) x) :
    (∫ x in cycle.cell, D x) = 0 := by
  rw [Capped.Grid.cell,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le (neg_le_self (half_pos cycle.period_pos).le),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hD.intervalIntegrable _ _)]
  have h := hW (-(cycle.period/2))
  rw [←cycle_period,show -(cycle.period/2) + cycle.period = cycle.period/2 by ring] at h
  exact sub_eq_zero.mpr h

theorem mean_zero_of_periodic {W : ℝ → ℝ → ℝ → ℝ}
    (hω : 0 < ω) (hμ : 0 < μ) (hr : 0 < r₀)
    (hZ : ∀ j k, Regular ε (Z j k))
    (hf : ∀ j, p < j → Z j = 0) (h₀ : Z 0 = 0)
    (hs : ∀ j k, k ∉ shell j → Z j k = 0)
    (he : ∀ r ∈ Set.Ioo (0:ℝ) r₀, ∀ x, ∀ y ∈ domain ε,
      (displacement p Z r (x,y):ℂ) = polynomial p Z r x y)
    (hp : ∀ r ∈ Set.Ioo (0:ℝ) r₀, ∀ y ∈ domain ε, Function.Periodic (W r y) (2*π))
    (hd : ∀ r ∈ Set.Ioo (0:ℝ) r₀, ∀ y ∈ domain ε, ∀ x,
      HasDerivAt (W r y) (ω*μ*r * deriv (fun t => displacement p Z t (x,y)) r) x) :
    ∀ j, Z j 0 = 0 := by
  have h := conj_of_real hr hZ hf h₀ hs he
  intro j
  by_cases hj : j ∈ Icc 1 p
  swap
  · have hj' : j = 0 ∨ p < j := by rw [mem_Icc] at hj; omega
    rcases hj' with rfl | hj'
    · rw [h₀,Pi.zero_apply]
    rw [hf _ hj',Pi.zero_apply]
  funext y
  change Z j 0 y = 0
  by_cases hy : y ∈ domain ε
  swap
  · exact (hZ j 0).outside hy
  let A (i : ℕ) := ((i*(ω*μ):ℝ):ℂ)
  have hj' : 0 < j := (mem_Icc.mp hj).1
  have hA : A j ≠ 0 := by unfold A; positivity
  suffices A j * Z j 0 y = 0 from (mul_eq_zero.mp this).resolve_left hA
  refine separate_amplitudes (Icc 1 p) hr (fun i => A i * Z i 0 y) 0 ?_ hj
  intro r hr'
  let F (i : ℕ) (x : ℝ) := (r:ℂ)^i * (A i * synth Z i x y)
  have hc (i : ℕ) : Continuous (F i) := by
    have h₁ : Continuous (fun x => synth Z i x y) :=
      continuous_iff_continuousAt.mpr fun x => (synth_hasDerivAt Z i x y).continuousAt
    exact continuous_const.mul (continuous_const.mul h₁)
  have hc' : Continuous (fun x => ∑ i ∈ Icc 1 p, F i x) :=
    continuous_finsetSum _ fun i _ => hc i
  have hp' : Function.Periodic (fun x => (W r y x:ℂ)) (2*π) :=
    fun x => congrArg Complex.ofReal (hp r hr' y hy x)
  have hi : (∫ x in cycle.cell, ∑ i ∈ Icc 1 p, F i x) = 0 := by
    refine integral_zero hp' hc' fun x => ?_
    have hd' := (hd r hr' y hy x).ofReal_comp
    have h₁ : HasDerivAt (fun t => displacement p Z t (x,y)) (dr p Z r x y).re r :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (polynomial_hasDerivAt_r _ _ _ _ _)
    rw [h₁.deriv,Complex.ofReal_mul,real_of_conj (dr_conj h p r x y),rate_dr] at hd'
    exact hd'
  have hI : ∀ i ∈ Icc 1 p, IntegrableOn (F i) cycle.cell volume :=
    fun i _ => (hc i).continuousOn.integrableOn_compact isCompact_Icc
  rw [integral_finsetSum (Icc 1 p) (f := F) hI] at hi
  simp only [Pi.zero_apply,mul_zero,sum_const_zero]
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr cycle.period_pos.ne')
  rw [mul_zero,←hi,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold F
  rw [integral_const_mul,integral_const_mul,shell_integral _ _ _ (hs i 0)]
  ring

end GsqgSingular.Carrier
