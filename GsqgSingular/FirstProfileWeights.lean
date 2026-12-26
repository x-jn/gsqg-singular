/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileErrors
public import GsqgSingular.PropagatorJetScale
public import GsqgSingular.PacketBudgetCarrier

@[expose] public section

/-!
# Removing the first-strip jet weights

The singular-order dependence is retained in the power of the
correction ball. The trace constants at fixed spatial order need
not be uniform as the exponent tends to two.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Propagator PacketBudget

variable {α L hi f : ℝ} {m : ℕ}

theorem ratio_eq (α L : ℝ) (m : ℕ) :
    ((jetRatio α L)⁻¹)^(m+1) = L ^ loss α m := by
  have hi : (jetRatio α L)⁻¹ = (L^40)^singularOrder α := by
    rw [jetRatio,one_div,inv_pow,inv_inv]
  rw [hi,← pow_mul,← pow_mul,← Real.rpow_natCast]
  congr 1
  unfold loss singularOrder FirstScale.lossOrder
  push_cast
  ring

theorem first_freq (hL : 0 < L) : L ^ (-78:ℝ) = FirstStretch.freq L := by
  rw [Real.rpow_neg hL.le,show (78:ℝ) = ↑(78:ℕ) by norm_num,Real.rpow_natCast,
    FirstStretch.freq,inv_pow]

theorem weight_decay (hL : 1 ≤ L) (α : ℝ) (m : ℕ) :
    firstJetWeight (jetRatio α L) (1/L^78) m 0 * L ^ (-ballPower α m) ≤
      FirstStretch.freq L ^ 2 := by
  have hp := zero_lt_one.trans_le hL
  have h : loss α m + -ballPower α m ≤ -78 := by
    unfold ballPower
    linarith only [loss_nonneg α m]
  have hs : 1/L^78 = FirstStretch.freq L := by rw [FirstStretch.freq,inv_pow,one_div]
  rw [firstJetWeight,ratio_eq,hs,mul_right_comm,← Real.rpow_add hp,sq]
  exact mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow_of_exponent_le hL h).trans_eq (first_freq hp)) (freq_pos hp).le

theorem correction_size (hL : 1 ≤ L) (hf : 0 < f) (hh : f ≤ hi) (α : ℝ) (m : ℕ) :
    (1+f)^m * firstJetWeight (jetRatio α L) (1/L^78) m 0 * L ^ (-ballPower α m) ≤
      (1+hi)^m * L^2 * FirstStretch.freq L ^ 2 := by
  have hp := zero_lt_one.trans_le hL
  have hi' := hf.trans_le hh
  have hq := firstJetWeight_pos (jetRatio_bounds hL α).1
    (by positivity : 0 < 1/L^78) m 0
  rw [mul_assoc]
  refine mul_le_mul ?_ (weight_decay hL α m) (by positivity) (by positivity)
  exact (pow_le_pow_left₀ (by positivity) (add_le_add_right hh 1) m).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL))

end GsqgSingular.FirstProfile
