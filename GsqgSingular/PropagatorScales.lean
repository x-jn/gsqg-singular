module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Scale losses for the high-frequency estimate in ev:thin

The constants distinguish the lower frequency bound c from coercivity
and the late propagator bound. The early power does not depend on the
radius divisor P or the parameters of the derivative weights.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set

variable {Q L S c f C D Λ P d e a aI V : ℝ}

/-- On the scale Q = exp((log L)^2), every fixed lower threshold for L
is also a valid lower threshold for Q once L ≥ exp(1). -/
theorem le_analytic_scale (hL : Real.exp 1 ≤ L) :
    L ≤ Real.exp ((Real.log L)^2) := by
  have hp := (Real.exp_pos _).trans_le hL
  have hl : 1 ≤ Real.log L := (Real.le_log_iff_exp_le hp).mpr hL
  calc
    L = Real.exp (Real.log L) := (Real.exp_log hp).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)

/-- Conversion of the coercivity estimate when the early shear is at
most Q^d, where d is the exponent C_Λ. -/
theorem high_sqrt_power (hQ : 1 ≤ Q) (hc : 0 < c) (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hlarge : (C + 5/4) / c ≤ Q) :
    Real.sqrt ((C + 5/4 * Q^d) / c) ≤ Q^(1+d) := by
  have hQ₀ := zero_lt_one.trans_le hQ
  have hpow := Real.one_le_rpow hQ hd
  rw [Real.rpow_add hQ₀,Real.rpow_one]
  have hp := one_le_mul_of_one_le_of_one_le hQ hpow
  apply Real.sqrt_le_iff.mpr
  refine ⟨zero_le_one.trans hp,?_⟩
  calc
    _ ≤ (C + 5/4) / c * Q^d := by
      rw [div_mul_eq_mul_div (C + 5/4),add_mul]
      exact div_le_div_of_nonneg_right (add_le_add (le_mul_of_one_le_right hC hpow) le_rfl) hc.le
    _ ≤ Q * Q^d := mul_le_mul_of_nonneg_right hlarge (zero_le_one.trans hpow)
    _ ≤ _ := by rw [sq]; exact le_mul_of_one_le_right (zero_le_one.trans hp) hp

/-- The early contribution in ev:lv costs a fixed power of Q. -/
theorem high_early_power (hL : 1 ≤ L) (hlq : L ≤ Q) (hc : 0 < c) (hf : c ≤ f)
    (hlarge : 128 / c ≤ Q) (hp : P ∈ Icc 1 (L^20))
    (hD : 0 ≤ D) (hΛ : 0 ≤ Λ) (hd : D ≤ Q^d) (he : Λ ≤ Q^e) :
    128 * P * Q^2 / f * D * Λ ≤ Q^(23 + d + e) := by
  have hL₀ := zero_lt_one.trans_le hL
  have hQ := hL₀.trans_le hlq
  have hP₀ := zero_lt_one.trans_le hp.1
  have hP := hp.2.trans (pow_le_pow_left₀ hL₀.le hlq 20)
  have h₁ := (div_le_div_of_nonneg_left (by norm_num) hc hf).trans hlarge
  have hf₀ := hc.trans_le hf
  have heq : Q^(23:ℝ) = Q^(23:ℕ) := by norm_cast
  rw [Real.rpow_add hQ,Real.rpow_add hQ,heq]
  refine mul_le_mul (mul_le_mul ?_ hd hD (by positivity)) he hΛ (by positivity)
  calc
    _ = (128 / f) * P * Q^2 := by ring
    _ ≤ Q * Q^20 * Q^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul h₁ hP hP₀.le hQ.le) (sq_nonneg _)
    _ = _ := by ring

/-- S ≤ L^41/c follows from S = c₀ L^41/f, c₀ ≤ 1 and c ≤ f.
The entire loss P ≤ L^20 is absorbed at high frequencies. -/
theorem high_late_power (hL : 0 < L) (hc : 0 < c)
    (hp : P ∈ Icc 1 (L^20)) (hS : S ≤ L^41 / c) (hC : 0 ≤ C) :
    128 * P * S * C * (1 / L^78) ≤ 128 * C / c / L^17 := by
  have hP := zero_lt_one.trans_le hp.1
  calc
    _ ≤ 128 * L^20 * (L^41 / c) * C * (1 / L^78) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ 128 * P)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp.2 (by norm_num))
            (by positivity))) hC) (by positivity)
    _ = _ := by field_simp

/-- The first strip gains one extra power since T = L^40. -/
theorem high_first_power (hL : 1 ≤ L) (hp : P ∈ Icc 1 (L^20)) (hC : 0 ≤ C) :
    32 * P * L^40 * C * (1 / L^78) ≤ 32 * C / L^17 := by
  have hL₀ := zero_lt_one.trans_le hL
  calc
    _ ≤ 32 * L^20 * L^40 * C * (1 / L^78) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp.2 (by norm_num)) (by positivity)) hC) (by positivity)
    _ = 32 * C / L^18 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hL (by decide : 17 ≤ 18))

/-- The moving high-frequency part of ev:linn from the two-window
estimate of ev:lv. The exponent e occurs once through the generator
factor λ and once through a bound for the early evolution. -/
theorem ev_thin_moving {m U : ℝ} (hL : 1 ≤ L) (hlq : L ≤ Q)
    (hc : 0 < c) (hf : c ≤ f) (hlarge : 128 / c ≤ Q)
    (hp : P ∈ Icc 1 (L^20)) (hS : S ≤ L^41 / c)
    (hm : 0 < m) (hU : 0 ≤ U) (hscale : (U + 5/4) / m ≤ Q) (he : 0 ≤ e)
    (hC : 0 ≤ C) (ha : 0 ≤ a) (haI : 0 ≤ aI)
    (hv : V ≤ 128 * P * Q^2 / f * Real.sqrt ((U + 5/4 * Q^e) / m) * Q^e * aI +
      128 * P * S * C * (1 / L^78) * a) :
    V ≤ 128 * C / c / L^17 * a + Q^(24 + 2 * e) * aI := by
  have hQ := hL.trans hlq
  have hq₀ := zero_lt_one.trans_le hQ
  have hD := high_sqrt_power hQ hm hU he hscale
  have h₁ := high_early_power hL hlq hc hf hlarge hp
    (Real.sqrt_nonneg _) (Real.rpow_pos_of_pos hq₀ e).le hD le_rfl
  rw [show (23:ℝ) + (1 + e) + e = 24 + 2 * e by ring] at h₁
  have h₂ := high_late_power (zero_lt_one.trans_le hL) hc hp hS hC
  rw [add_comm]
  exact hv.trans (add_le_add (mul_le_mul_of_nonneg_right h₁ haI)
    (mul_le_mul_of_nonneg_right h₂ ha))

end GsqgSingular.Propagator
