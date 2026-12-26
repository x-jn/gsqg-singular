/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfileReach
public import GsqgSingular.PacketBudgetGeometry

@[expose] public section

/-!
# Physical radii for ep:uout

The threshold is chosen after the support exponent and the gSQG parameter.
It is uniform in the admissible time, which can grow as L⁴⁰, as well
as in the terminal data and number of subsequent strips.
-/

noncomputable section
open Filter Set

namespace GsqgSingular.EarlyProfile
open PacketBudget (radius radius_gap radius_large radius_pos)
open StripTimes (nextScale power_absorbed q q_pos)

def innerRadius (α l : ℝ) := radius α 60 l / (100*l^2)

theorem radii_budget {α : ℝ} (ha : 1 < α) (hu : α < 2) (P : ℝ) :
    ∀ᶠ l : ℝ in atTop,
      let d := radius α 20 l
      let Rplus := radius α 40 l
      let Rout := radius α 60 l
      let R0 := innerRadius α l
      8 ≤ d ∧ d + q l ^ P ≤ Rplus ∧ 1 ≤ R0 ∧ Rplus + d + q l ^ P < R0 ∧
      ∀ S : ℝ, 0 ≤ S → S ≤ nextScale l ^ 40 → l^2*(2*R0+S*q l ^ 4) ≤ Rout/2 := by
  have ha' := zero_lt_one.trans ha
  filter_upwards [eventually_gt_atTop (0:ℝ), power_absorbed 1 2 zero_lt_one,
    power_absorbed 1 (5/4*40) zero_lt_one,
    radius_large ha' hu (by norm_num : (1:ℝ) ≤ 20) (by norm_num : (0:ℝ) < 1/8) 0,
    radius_gap ha (by norm_num : (0:ℝ) < 20) (by norm_num : (20:ℝ) < 40)
      (by norm_num : (0:ℝ) < 1/2) 0,
    radius_large ha' hu (by norm_num : (1:ℝ) ≤ 40) (by norm_num : (0:ℝ) < 1/2) P,
    radius_gap ha (by norm_num : (0:ℝ) < 40) (by norm_num : (40:ℝ) < 60)
      (by norm_num : (0:ℝ) < 1/400) 1,
    radius_large ha' hu (by norm_num : (1:ℝ) ≤ 60) (by norm_num : (0:ℝ) < 1/4) 6]
    with l hl hs ht hd hr hP hR ho
  have hq := q_pos l
  have hrp := radius_pos α 40 l
  rw [one_mul,Real.rpow_two,Real.rpow_one] at hs
  rw [one_mul,Real.rpow_mul hl.le,Real.rpow_one, show (40:ℝ) = ((40:ℕ):ℝ) by norm_num,
    Real.rpow_natCast] at ht
  rw [Real.rpow_zero] at hd
  rw [Real.rpow_zero,one_mul] at hr
  have h₁ : 8 ≤ radius α 20 l := by linarith only [hd]
  have h₂ : radius α 20 l + q l ^ P ≤ radius α 40 l := by linarith only [hr,hP]
  have h₃ : 4 * radius α 40 l ≤ innerRadius α l := by
    apply (le_div_iff₀ (by positivity : 0 < 100*l^2)).mpr
    rw [Real.rpow_one] at hR
    have hh := mul_le_mul_of_nonneg_right hs hrp.le
    linarith only [hh,hR]
  have hpow := Real.rpow_pos_of_pos hq P
  refine ⟨h₁,h₂,by linarith only [h₁,h₂,hpow,h₃],by linarith only [h₁,h₂,hpow,h₃],
    fun S hS hb => ?_⟩
  apply support_budget hl (radius_pos α 60 l).le rfl
  rw [show (6:ℝ) = ((6:ℕ):ℝ) by norm_num,Real.rpow_natCast] at ho
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul hs (hb.trans ht) hS hq.le) (show 0 ≤ q l ^ 4 by positivity)
  linarith only [hh,ho]

end GsqgSingular.EarlyProfile
