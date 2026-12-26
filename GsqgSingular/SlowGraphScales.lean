/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetGeometry
public import GsqgSingular.WaveClockScales

@[expose] public section

/-!
# The slow radius and its margin over fixed powers of Q

Here the exponent of the packet mass, the vertical order and the desired
horizontal moment stay fixed as the preceding scale tends to infinity.
-/

noncomputable section
open Filter Real
namespace GsqgSingular.SlowGraph
open StripTimes PacketBudget

variable {α A l K : ℝ}

def unitScale (α A l : ℝ) := radius α 20 l / (cap A l * q l)
def sizeScale (l : ℝ) := epsilon l ^ 3

theorem cap_pos (A l : ℝ) : 0 < cap A l := pow_pos (mass_pos A l) 2

theorem unit_pos (α A l : ℝ) : 0 < unitScale α A l :=
  div_pos (radius_pos _ _ _) (mul_pos (cap_pos A l) (q_pos l))

theorem size_pos (l : ℝ) : 0 < sizeScale l := pow_pos (epsilon_pos l) 3

theorem unit_large (ha : 0 < α) (hu : α < 2) (A : ℝ) (hK : 0 < K) (n : ℕ) :
    ∀ᶠ l in atTop, K * q l ^ n ≤ unitScale α A l := by
  filter_upwards [radius_large ha hu (by norm_num : (1:ℝ) ≤ 20)
    (inv_pos.mpr hK) ((n:ℝ) + (A*2 + 1))] with l h
  have hq := q_pos l
  rw [le_inv_mul_iff₀ hK, Real.rpow_add hq, Real.rpow_add hq,
    Real.rpow_natCast, Real.rpow_one] at h
  rw [unitScale, le_div_iff₀ (mul_pos (cap_pos A l) hq), cap_eq, mul_assoc]
  exact h

theorem radius_eight (ha : 0 < α) (hu : α < 2) :
    ∀ᶠ l in atTop, 8 ≤ radius α 20 l := by
  filter_upwards [radius_large ha hu (by norm_num : (1:ℝ) ≤ 20)
    (show (0:ℝ) < 1/8 by norm_num) 0] with l h
  rw [Real.rpow_zero] at h
  linarith

theorem size_small (m : ℕ) :
    ∀ᶠ l in atTop, q l ^ m * sizeScale l ≤ 1/32 := by
  filter_upwards [(epsilon_little_o (m:ℝ) (show (0:ℝ) < 3 by norm_num)).def
    (show (0:ℝ) < 1/32 by norm_num)] with l h
  have hq := q_pos l
  have he := epsilon_pos l
  rw [Real.rpow_natCast, Real.rpow_ofNat, Real.norm_of_nonneg (by positivity),
    norm_one, mul_one] at h
  exact h

theorem field_small (ha : 1 < α) (A : ℝ) :
    ∀ᶠ l in atTop, q l ^ 2 * (q l ^ (2002+4*A) * width α l ^ (-2*(α-1)/5))
      ≤ sizeScale l / 2 := by
  have hβ : 0 < 2*(α-1)/5 := by linarith
  filter_upwards [(width_little_o (zero_lt_one.trans ha) hβ (2+(2002+4*A)) 3).def
    (show (0:ℝ) < 1/2 by norm_num)] with l h
  have hq := q_pos l
  have hw := width_pos α l
  have he := epsilon_pos l
  rw [Real.rpow_add hq, Real.rpow_two, Real.rpow_ofNat,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    show -(2*(α-1)/5) = -2*(α-1)/5 by ring] at h
  rw [← mul_assoc, sizeScale]
  linarith

theorem time_small : ∀ᶠ l in atTop, nextScale l ^ 40 ≤ q l := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (polynomial_little_o 40 (show (0:ℝ) < 1 by norm_num)).def one_pos] with l hl h
  have hq := q_pos l
  rw [Real.rpow_one, Real.rpow_ofNat, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg hq.le, one_mul] at h
  exact h

theorem distortion_small : ∀ᶠ l in atTop, l ^ 2 ≤ q l := by
  simpa only [Real.rpow_two, Real.rpow_one, one_mul] using
    power_absorbed 1 2 (show (0:ℝ) < 1 by norm_num)

theorem high_small (hi : ℝ) : ∀ᶠ l : ℝ in atTop, hi*l^2 ≤ exp l := by
  filter_upwards [eventually_ge_atTop (hi*6), eventually_gt_atTop (0:ℝ)] with l hh hl
  have hs := Real.pow_div_factorial_le_exp l hl.le 3
  norm_num [Nat.factorial] at hs
  linarith only [hs,mul_le_mul_of_nonneg_right hh (sq_nonneg l)]

end GsqgSingular.SlowGraph
