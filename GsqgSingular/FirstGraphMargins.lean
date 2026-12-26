/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstGraphReserve

@[expose] public section

/-!
# Power inequalities for the first strip
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
namespace GsqgSingular.FirstGraph.Scale

open PacketBudget Filter

variable {L B c α C A : ℝ} {p : ℕ}

theorem exp_margin (B : ℝ) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, Real.exp (-(c*L)) ≤ (L^(-B))^2 := by
  filter_upwards [eventually_gt_atTop 0, power_exp_small 1 0 (-B + -B) hc zero_lt_one]
    with L hL h
  rwa [Real.rpow_zero,one_mul,one_mul,one_mul,neg_mul,Real.rpow_add hL,← sq] at h

theorem period_margin (hB : 1000 ≤ B) (hL : 1 ≤ L) (hC : C ≤ L) :
    C * (1/L^(3*B+500)) ≤ (L^(-B))^2 := by
  have hl := zero_lt_one.trans_le hL
  have hr : 0 < L^(3*B+500) := Real.rpow_pos_of_pos hl _
  refine (mul_le_mul_of_nonneg_right hC (by positivity)).trans ?_
  rw [one_div,← Real.rpow_neg hl.le]
  calc
    _ = L^(1 + -(3*B+500)) := by rw [Real.rpow_add hl,Real.rpow_one]
    _ ≤ L^(-B + -B) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
    _ = _ := by rw [Real.rpow_add hl,sq]

theorem degree_margin (hB : 1000 ≤ B) (hp : degree B ≤ p) (hL : 1 ≤ L) (hC : C ≤ L) :
    C * (L^(-78:ℝ))^2 * L^defect p ≤ (L^(-B))^2 := by
  have hl := zero_lt_one.trans_le hL
  have hd : defect p ≤ defect (degree B) := by
    unfold defect
    exact mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (Nat.sub_le_sub_right hp 1)) (by norm_num)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (sq_nonneg _))
    (Real.rpow_pos_of_pos hl _).le).trans ?_
  rw [sq,← Real.rpow_add hl,sq,← Real.rpow_add hl]
  calc
    _ = L^(1+(-78 + -78)+defect p) := by
      conv_rhs => rw [Real.rpow_add hl,Real.rpow_add hl,Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by linarith only [hB,hd,defect_le B])

theorem amplitude_margin (hL : 1 ≤ L) (hC : C ≤ L) :
    C * L^(-78:ℝ) ≤ 1/L := by
  have hl := zero_lt_one.trans_le hL
  calc
    _ ≤ L * L^(-78:ℝ) := mul_le_mul_of_nonneg_right hC (Real.rpow_pos_of_pos hl _).le
    _ = L^(1 + -78 : ℝ) := by rw [Real.rpow_add hl,Real.rpow_one]
    _ ≤ L^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    _ = 1/L := by rw [Real.rpow_neg hl.le,Real.rpow_one,one_div]

theorem amplitude_inv (hL : 0 < L) : L^78 * L^(-78:ℝ) = 1 := by
  rw [← Real.rpow_natCast,← Real.rpow_add hL]
  norm_num

theorem tail_margin (hL : 1 ≤ L) (n : ℕ) (hn : n ≤ 77) :
    L^n * L^(-78:ℝ) ≤ 1/L := by
  have hl := zero_lt_one.trans_le hL
  have hn' : (n:ℝ) ≤ 77 := by exact_mod_cast hn
  rw [← Real.rpow_natCast,← Real.rpow_add hl]
  refine (Real.rpow_le_rpow_of_exponent_le hL (show (n:ℝ) + -78 ≤ -1 by linarith)).trans_eq ?_
  rw [Real.rpow_neg hl.le,Real.rpow_one,one_div]

theorem slot_margin {x y z X Y Z U : ℝ} (hL : 1 ≤ L) (hU : 0 ≤ U)
    (hx : x ≤ X * L^(-78:ℝ)) (hy : y ≤ Y * L^2 * (L^(-78:ℝ))^2)
    (hy₀ : 0 ≤ Y) (hz : z ≤ Z * L^(-78:ℝ)) (hz₀ : 0 ≤ z) :
    L^78 * U * (1/L) * x + L^78 * U * L^4 * y + L^78 * U * L^4 * (16 * z^2) ≤
      U * (X + Y + 16*Z^2) * (1/L) := by
  have hl := zero_lt_one.trans_le hL
  let r := L^(-78:ℝ)
  have hr : L^78 * r = 1 := amplitude_inv hl
  have h₁ : L^78 * U * (1/L) * x ≤ U * X * (1/L) := by
    refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq ?_
    change L^78 * U * (1/L) * (X*r) = _
    calc
      _ = U * X * (1/L) * (L^78*r) := by ring
      _ = _ := by rw [hr,mul_one]
  have h₂ : L^78 * U * L^4 * y ≤ U * Y * (1/L) := by
    refine (mul_le_mul_of_nonneg_left hy (by positivity)).trans ?_
    calc
      _ = U * Y * (L^6*r) * (L^78*r) := by unfold r; ring
      _ ≤ _ := by
        rw [hr,mul_one]
        exact mul_le_mul_of_nonneg_left (tail_margin hL 6 (by decide)) (by positivity)
  have h₃ : L^78 * U * L^4 * (16 * z^2) ≤ U * (16*Z^2) * (1/L) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hz₀ hz 2) (by norm_num : (0:ℝ) ≤ 16)) (by positivity)).trans ?_
    calc
      _ = U * (16*Z^2) * (L^4*r) * (L^78*r) := by unfold r; ring
      _ ≤ _ := by
        rw [hr,mul_one]
        exact mul_le_mul_of_nonneg_left (tail_margin hL 4 (by decide)) (by positivity)
  linarith only [h₁,h₂,h₃]

end GsqgSingular.FirstGraph.Scale
