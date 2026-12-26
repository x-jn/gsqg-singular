/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphWork
public import GsqgSingular.PropagatorJetScale
public import GsqgSingular.PacketBudgetCarrier
public import GsqgSingular.PacketBudgetEarly

@[expose] public section

/-!
# Smallness on the full nonlinear domain

The term that persists at the left endpoint can pay an arbitrary
fixed power of Q. The active term is multiplied only by the terminal
bound for the stretch. The large early stretch is never charged to the
active term.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
open scoped Real ENNReal Topology
namespace GsqgSingular.LateIteration
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

open StripTimes PacketBudget Propagator Real

variable {L R α d l : ℝ} {b c m : ℕ}

theorem ratio_power (L α : ℝ) (m : ℕ) :
    ((jetRatio α L)⁻¹)^(m+1) = L^loss α m := by
  rw [jetRatio,one_div,inv_pow (L^40) (singularOrder α),inv_inv,← pow_mul,← pow_mul,← Real.rpow_natCast]
  congr 1
  unfold loss FirstScale.lossOrder singularOrder
  push_cast
  ring

theorem polynomial_room (hL : 1 ≤ L)
    (h : 128 * (R^m + 1) ≤ L) (α : ℝ) :
    1 + R^m * L^loss α m ≤ L^ballPower α m / 128 := by
  have h₀ := Real.one_le_rpow hL (loss_nonneg α m)
  have hp := zero_lt_one.trans_le hL
  have hg : loss α m + 1 ≤ ballPower α m := by
    unfold ballPower
    linarith only [loss_nonneg α m]
  calc
    _ ≤ (R^m + 1) * L^loss α m := by rw [add_mul,one_mul]; linarith
    _ ≤ (L / 128) * L^loss α m :=
      mul_le_mul_of_nonneg_right (by linarith only [h]) (zero_le_one.trans h₀)
    _ = L^(loss α m + 1) / 128 := by rw [Real.rpow_add_one hp.ne']; ring
    _ ≤ _ := div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hL hg) (by norm_num)

theorem first_component (P : Moving) {W : ℝ}
    (hW : 0 ≤ W) (hu : W ≤ q l ^ b) (hb : P.B = q l ^ c)
    (hr : P.r₀ ≤ 1) (hd : d * nextScale l ≤ P.h * P.S)
    (he : q l ^ (b*m + c*(m+1)) * exp (-d*nextScale l) ≤ 1) :
    W^m * (P.B^(m+1) * P.re) ≤ 1 := by
  have hg : P.re ≤ exp (-d * nextScale l) := by
    change P.r₀ * exp (P.h * -P.S) ≤ _
    refine (mul_le_of_le_one_left (exp_pos _).le hr).trans (exp_le_exp.mpr ?_)
    rw [mul_neg,neg_mul]
    exact neg_le_neg hd
  rw [← mul_assoc,hb]
  refine le_trans ?_ he
  rw [pow_add (q l) (b*m) (c*(m+1)),pow_mul,pow_mul]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hW hu _)
      (pow_nonneg (pow_nonneg (q_pos _).le _) _)) hg P.re_pos.le (by
        have hq := q_pos l
        positivity)

theorem active_component (P : Moving) {W : ℝ} (hR : 1 ≤ R) (hW : 0 ≤ W)
    (hη : P.η = jetRatio α P.L) (hr : P.r₀ ≤ 1) (t : P.Time)
    (hlate : -P.S ≤ t.val → W ≤ R) (m : ℕ) :
    W^m * ((P.η⁻¹)^(m+1) * activeAmplitude P.r₀ P.h P.S t) ≤ R^m * P.L^loss α m := by
  have hp := (rpow_pos_of_pos P.Lpos (loss α m)).le
  rw [hη,ratio_power,activeAmplitude]
  split
  · rw [mul_zero,mul_zero]
    exact mul_nonneg (pow_nonneg (zero_le_one.trans hR) _) hp
  rename_i h
  rw [← mul_assoc]
  have ht : amplitude P.r₀ P.h t ≤ 1 :=
    (amplitude_le P.rpos.le P.growth t.property.2).trans hr
  exact (mul_le_of_le_one_right (mul_nonneg (pow_nonneg hW _) hp) ht).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hW (hlate (le_of_not_gt h)) _) hp)

theorem jet_room (hd : 0 < d) (hR : 1 ≤ R) (α : ℝ) (b c m : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ P : Moving, P.L = nextScale l → P.B = q l ^ c →
      P.η = jetRatio α P.L → P.r₀ ≤ 1 → d * nextScale l ≤ P.h * P.S →
      ∀ t : P.Time, ∀ W : ℝ, 0 ≤ W → W ≤ q l ^ b → (-P.S ≤ (t:ℝ) → W ≤ R) →
      W ^ m * P.w m t ≤ (nextScale l)^ballPower α m / 128 := by
  have hL : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 5/4)
  filter_upwards [hL.eventually_ge_atTop (128 * (R^m + 1)),
    precursor_cost hd zero_lt_one ((b*m + c*(m+1) : ℕ):ℝ) 0] with l h hq
  rw [Real.rpow_natCast,zero_mul,exp_zero,mul_one] at hq
  intro P hP hB hη hr hS t W hW hu hw
  rw [Moving.w,jetWeight,mul_add]
  refine (add_le_add (first_component P hW hu hB hr hS hq)
    (active_component P hR hW hη hr t hw m)).trans ?_
  rw [← hP] at h ⊢
  exact polynomial_room P.large h α

end GsqgSingular.LateIteration
