/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungControl
public import GsqgSingular.PreparedYoungMasks
public import GsqgSingular.LateGraphWork

@[expose] public section

/-!
# Three time profiles for the initial packet

The two terms with a derivative on the cutoff are divided by its
actual length. The late estimate keeps the square of the instantaneous
amplitude, so the size at the joining time is not replaced by its final
value in the source norm.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set Real Filter
open scoped ENNReal
namespace GsqgSingular.PreparedYoung.Packet
open LateGraph (Moving)
open StripTimes (epsilon epsilon_pos q q_pos q_ge_one nextScale)
open PacketBudget (radius radius_pos)

variable {α l A Ω c Δ : ℝ} {i : ℕ} {P : Moving}

def linear (P : Moving) (i : ℕ) (t : P.Time) :=
  if -P.S ≤ (t:ℝ) then P.r t else P.Q^i * P.re

def square (P : Moving) (d : ℕ) (t : P.Time) := P.L^d * P.r t ^ 2

def remSize (P : Moving) (i : ℕ) (Δ : ℝ) (t : P.Time) :=
  linear P i t / Δ + square P 2 t + square P 40 t / Δ

def highSize (P : Moving) (l : ℝ) (t : P.Time) :=
  epsilon l ^ 2 + (if (t:ℝ) ≤ -P.S then 0 else square P 2 t)

theorem linear_pos (P : Moving) (i : ℕ) (t : P.Time) : 0 < linear P i t := by
  unfold linear
  split
  · exact P.r_pos _
  exact mul_pos (pow_pos P.Qpos _) P.re_pos

theorem square_pos (P : Moving) (d : ℕ) (t : P.Time) : 0 < square P d t :=
  mul_pos (pow_pos P.Lpos _) (sq_pos_of_pos (P.r_pos _))


theorem remSize_pos (P : Moving) (i : ℕ) (hΔ : 0 < Δ) (t : P.Time) :
    0 < remSize P i Δ t :=
  add_pos (add_pos (div_pos (linear_pos _ _ _) hΔ) (square_pos ..))
    (div_pos (square_pos ..) hΔ)

theorem high_early {t : P.Time} (ht : (t:ℝ) ∈ P.I) (l : ℝ) :
    highSize P l t = epsilon l ^ 2 := by
  rw [highSize,ite_eq_left ht.2,add_zero]

theorem high_late {t : P.Time} (l : ℝ) :
    highSize P l t ≤ epsilon l ^ 2 + P.L^2 * P.r t ^ 2 := by
  apply add_le_add le_rfl
  split
  · exact (square_pos P 2 t).le
  exact le_rfl

theorem linear_early (hQ : 1 ≤ P.Q) {t : P.Time} (ht : (t:ℝ) ∈ P.I) (i : ℕ) :
    linear P i t ≤ P.Q^i * P.re := by
  unfold linear
  split
  · exact (P.r_mono ht.2).trans
      (le_mul_of_one_le_left P.re_pos.le (one_le_pow₀ hQ))
  exact le_rfl

theorem linear_late {t : P.Time} (ht : (t:ℝ) ∈ P.J) (i : ℕ) :
    linear P i t = P.r t := by rw [linear,ite_eq_left ht.1]

theorem linear_bound (h : P.Q^i ≤ exp (P.h * P.S)) (t : P.Time) :
    linear P i t ≤ P.r₀ := by
  unfold linear
  split
  · exact Propagator.amplitude_le P.rpos.le P.growth t.property.2
  refine (mul_le_mul_of_nonneg_right h P.re_pos.le).trans_eq ?_
  rw [Moving.re,Moving.r,Propagator.amplitude,mul_left_comm,← exp_add,
    mul_neg,add_neg_cancel,exp_zero,mul_one]


theorem terminal_product (hr : P.r₀ ≤ P.L^(-78:ℝ)) {d : ℕ} (hd : d ≤ 78) :
    P.L^d * P.r₀ ≤ 1 := by
  have hd' : (d:ℝ) ≤ 78 := by exact_mod_cast hd
  rw [← Real.rpow_natCast]
  refine (mul_le_mul_of_nonneg_left hr (Real.rpow_pos_of_pos P.Lpos _).le).trans ?_
  rw [← Real.rpow_add P.Lpos]
  exact Real.rpow_le_one_of_one_le_of_nonpos P.large (by linarith)

theorem square_bound (hr : P.r₀ ≤ P.L^(-78:ℝ)) {d : ℕ} (hd : d ≤ 78) (t : P.Time) :
    square P d t ≤ P.r t := by
  have ht : P.r t ≤ P.r₀ := Propagator.amplitude_le P.rpos.le P.growth t.property.2
  rw [square,sq,← mul_assoc]
  exact mul_le_of_le_one_left (P.r_pos _).le
    ((mul_le_mul_of_nonneg_left ht (pow_nonneg P.Lpos.le _)).trans (terminal_product hr hd))

theorem terminal_one (hr : P.r₀ ≤ P.L^(-78:ℝ)) : P.r₀ ≤ 1 :=
  hr.trans (Real.rpow_le_one_of_one_le_of_nonpos P.large (by norm_num))

theorem rem_bound (hr : P.r₀ ≤ P.L^(-78:ℝ)) (h : P.Q^i ≤ exp (P.h * P.S))
    (hΔ : 1 ≤ Δ) (t : P.Time) :
    remSize P i Δ t ≤ 3*P.r₀ := by
  have ht : P.r t ≤ P.r₀ := Propagator.amplitude_le P.rpos.le P.growth t.property.2
  have h₀ := (div_le_self (linear_pos P i t).le hΔ).trans (linear_bound h t)
  have h₁ := (square_bound hr (show 2 ≤ 78 by decide) t).trans ht
  have h₂ := (div_le_self (square_pos P 40 t).le hΔ).trans
    ((square_bound hr (by decide : 40 ≤ 78) t).trans ht)
  unfold remSize
  linarith only [h₀,h₁,h₂]


theorem price_small (ha : 1 < α) (hb : α < 2) (hc : 0 < c) (A : ℝ) (i : ℕ) :
    ∀ᶠ l : ℝ in atTop,
      1 ≤ radius α 30 l ∧ q l ^ A / radius α 30 l ≤ epsilon l ^ 3 ∧
      q l ^ A * exp (-c * nextScale l) ≤ epsilon l ^ 3 ∧
      q l ^ i ≤ exp (c * nextScale l) ∧ epsilon l ≤ 1 := by
  filter_upwards [PacketBudget.remote_small ha hb A,
    PacketBudget.linear_decay hc A,PacketBudget.linear_decay hc (i:ℝ),
    PreparedYoung.compact_room ha hb 0,
    PacketBudget.tendsto_next.eventually_gt_atTop 0] with l h₁ h₂ h₃ h₄ hl
  have hd := radius_pos α 30 l
  have hq := Real.rpow_pos_of_pos (q_pos l) A
  have he : epsilon l ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr
    (Real.rpow_pos_of_pos hl _).le)
  have h₀ : 1 ≤ radius α 30 l := by
    have hx := h₄.2
    rw [Real.rpow_zero,one_mul] at hx
    linarith only [hx,h₄.1,sq_nonneg (q l)]
  refine ⟨h₀,le_trans ?_ h₁,h₂,?_,he⟩
  · unfold PacketBudget.remote
    rw [div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left (le_trans
      (div_le_div_of_nonneg_right h₄.1 hd.le) ?_) hq.le
    exact le_add_of_nonneg_right (Real.rpow_pos_of_pos (radius_pos ..) _).le
  rw [Real.rpow_natCast,neg_mul,Real.exp_neg,← div_eq_mul_inv] at h₃
  exact (div_le_one (exp_pos _)).mp (h₃.trans (pow_le_one₀ (epsilon_pos l).le he))


theorem high_bound (hr : P.r₀ ≤ P.L^(-78:ℝ)) (hp : P.Q^i ≤ exp (P.h * P.S))
    (hΔ : 0 < Δ) (hΩ : 1 ≤ Ω)
    (hcost : q l ^ A / Δ ≤ epsilon l ^ 3)
    (he : q l ^ A * exp (-(P.h * P.S)) ≤ epsilon l ^ 3) (he' : epsilon l ≤ 1)
    (t : P.Time) {ω : ℝ} (hω : 0 ≤ ω) (hA : ω ≤ q l ^ A)
    (hl : (t:ℝ) ∈ P.J → ω ≤ Ω) :
    ω * remSize P i Δ t ≤ (Ω+3) * highSize P l t := by
  have ht : P.r t ≤ P.r₀ := Propagator.amplitude_le P.rpos.le P.growth t.property.2
  have hL := (linear_bound hp t).trans (terminal_one hr)
  have hP := (square_bound hr (by decide : 40 ≤ 78) t).trans (ht.trans (terminal_one hr))
  have hh {x : ℝ} (hx' : x ≤ 1) :
      ω * (x / Δ) ≤ epsilon l ^ 2 := by
    rw [← mul_div_assoc]
    have hq := (mul_le_of_le_one_right hω hx').trans hA
    exact ((div_le_div_of_nonneg_right hq hΔ.le).trans hcost).trans
      (pow_le_pow_of_le_one (epsilon_pos l).le he' (by decide))
  have h₁ := hh hL
  have h₂ := hh hP

  rw [remSize,mul_add,mul_add]
  by_cases h : (t:ℝ) ≤ -P.S
  · rw [highSize,ite_eq_left h,add_zero]
    have h₃ : square P 2 t ≤ exp (-(P.h * P.S)) := by
      refine (square_bound hr (by decide) _).trans ((P.r_mono h).trans ?_)
      rw [Moving.r,Propagator.amplitude,mul_neg]
      exact mul_le_of_le_one_left (exp_pos _).le (terminal_one hr)
    have h₄ := (mul_le_mul hA h₃ (square_pos ..).le
      (Real.rpow_pos_of_pos (q_pos l) _).le).trans
      (he.trans (pow_le_pow_of_le_one (epsilon_pos l).le he' (by decide : 2 ≤ 3)))
    linarith only [h₁,h₂,h₄,mul_nonneg (zero_le_one.trans hΩ) (sq_nonneg (epsilon l))]
  rw [highSize,ite_eq_right h]
  have h₃ := mul_le_mul_of_nonneg_right (hl ⟨(not_le.mp h).le,t.property.2⟩)
    (square_pos P 2 t).le
  linarith only [h₁,h₂,h₃,mul_nonneg (zero_le_one.trans hΩ) (sq_nonneg (epsilon l)),
    (square_pos P 2 t).le,sq_nonneg (epsilon l)]

end GsqgSingular.PreparedYoung.Packet
