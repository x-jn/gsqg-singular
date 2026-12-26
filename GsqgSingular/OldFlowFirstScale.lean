/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldBudget
public import GsqgSingular.CausalObservedBudget
public import GsqgSingular.FirstScale

@[expose] public section

/-!
# The first-strip period and exterior error

The exponent α−1 enters in both estimates. The threshold can depend on
α and the fixed upper frequency bound, and is uniform in the row index.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real Filter FirstScale Scales
open Causal.Observed (cutoff cutoff_pos)
set_option maxRecDepth 4096

variable {α κ k δ l : ℝ}

theorem first_period_cost (ha : 1 < α) (hu : α < 2) (hl : 1 ≤ l) (hk : 4*k ≤ l)
    (hκ : 0 < κ) (hκ' : κ ≤ k) (he : δ = κ / (waveCount α l : ℝ)) :
    4*δ*l^6 ≤ 1 ∧ δ^(α-1) ≤ k^(α-1)*(l⁻¹)^400 := by
  subst δ
  have hl' := zero_lt_one.trans_le hl
  have hk' := hκ.trans_le hκ'
  have hperiod : 0 ≤ periodLoss α := by unfold periodLoss; positivity
  have h₀ := reciprocal_period (α := α) hl' hκ hκ' zero_lt_one
  rw [Real.rpow_one,Real.rpow_one,mul_one] at h₀
  have h₁ : l^7 ≤ l^(waveExponent α) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hl
      (by norm_num; linarith only [(waveExponent_large (zero_lt_one.trans ha) hu).1])
  constructor
  · have hx := h₀.trans (div_le_div_of_nonneg_left hk'.le (pow_pos hl' _) h₁)
    calc
      _ ≤ 4*(k/l^7)*l^6 := by gcongr
      _ = 4*k/l := by field_simp
      _ ≤ 1 := (div_le_one hl').mpr hk
  · have hx := reciprocal_period_q ha hl' hκ hκ'
    rw [inv_pow,← div_eq_mul_inv]
    exact hx.trans (div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hk' _).le
      (pow_pos hl' _) (by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num; linarith only [hperiod])))

theorem exterior_small (ha : 1 < α) (hu : α < 2) (m : ℕ) :
    ∀ᶠ b : ℝ in atTop, ∀ i : ℕ,
      8*H b (i+1)*cutoff α b i ^ (1-α) ≤ ((L b i)⁻¹)^m := by
  have hpos := zero_lt_one.trans ha
  have hcost := uniform_log_cost (p := 1/2) (q := 0) (ε := α/200*(α-1))
    (by norm_num) (by norm_num) (mul_pos (by positivity) (sub_pos.mpr ha)) 0 m 0 0
  filter_upwards [OldField.eventually_budget ha hu,hcost] with b hb he
  intro i
  have hl := L_pos b i
  have hD := exp_pos (α/100 * √(L b i))
  refine (hb i).2.2.2.2.2.trans ?_
  rw [← log_le_log_iff (Real.rpow_pos_of_pos hD _) (pow_pos (inv_pos.mpr hl) m),
    log_rpow hD,log_exp,sqrt_eq_rpow,log_pow,log_inv]
  linarith only [he i]

theorem first_exterior_small (ha : 1 < α) (hu : α < 2) :
    ∀ᶠ b : ℝ in atTop, ∀ i : ℕ,
      8*H b (i+1)*cutoff α b i ^ (-α)*L b i ^ 6 ≤ ((L b i)⁻¹)^400 := by
  filter_upwards [exterior_small ha hu 406] with b hb
  intro i
  have hl := L_pos b i
  have h₀ : 1 ≤ cutoff α b i :=
    Real.one_le_rpow (Real.one_le_exp (mul_nonneg
      (show 0 ≤ α/100 by linarith only [ha]) (sqrt_nonneg _)))
      (show 0 ≤ 1-(α-1)/20 by linarith only [hu])
  have h₁ := Real.rpow_le_rpow_of_exponent_le h₀ (show -α ≤ 1-α by linarith)
  have h₂ := (mul_le_mul_of_nonneg_left h₁ (mul_nonneg (by norm_num : (0:ℝ) ≤ 8)
    (H_pos b (i+1)).le)).trans (hb i)
  refine (mul_le_mul_of_nonneg_right h₂ (pow_pos hl 6).le).trans_eq ?_
  rw [show (406:ℕ) = 400+6 by decide,pow_add,mul_assoc,← mul_pow,inv_mul_cancel₀ hl.ne',
    one_pow,mul_one]

end GsqgSingular.OldFlow
end
