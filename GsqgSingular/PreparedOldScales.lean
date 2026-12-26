/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedOldVelocity
public import GsqgSingular.PreparedOldMass
public import GsqgSingular.PacketBudgetExterior

@[expose] public section

/-!
# Uniform choice of scales in the prepared old potential

H is the constant in the upper bound for the clock, C is the exponent
in the mass Q^C, and G is the Gevrey constant after the spatial cutoff.
The final estimates hold above a single scale threshold chosen before
the path of the clock or the old velocity is known.
-/

noncomputable section
open Real Filter
open scoped ContDiff Topology
namespace GsqgSingular.PreparedOld
open StripTimes PacketBudget

variable {α C G H lo : ℝ}

theorem scale_choice (ha : 1 < α) (hu : α < 2) (hH : 0 ≤ H)
    (hC : 0 < C) (hG : 0 < G) (m : ℕ) :
    ∀ᶠ l : ℝ in atTop, 2 ≤ boxSize α l ∧ m+3 ≤ rounds (mass C l) ∧
      Scales G (radius α 20 l) (xi α C G l) (rounds (mass C l)) ∧
      ∀ lam : ℝ, 0 < lam → lam ≤ exp ((2*H+1)*l) →
        lam / (cells H l : ℝ) ≤ xi α C G l ∧
        4 * boxSize α l < 2*π / (lam / (cells H l : ℝ)) := by
  have hf := zero_lt_one.trans_le (xiFactor_ge hG.le)
  have he := zero_lt_one.trans ha
  have hj : (1:ℝ) ≤ 20 := by norm_num
  filter_upwards [radius_large he hu hj (by norm_num : 0 < (1:ℝ)/2) 0,
    radius_large he hu hj (by positivity : 0 < (2*xiFactor G)⁻¹) (C*2),
    rounds_large hC (m+1), lattice_room ha hu hH hC.le hG.le,
    cell_room hH (by norm_num : (0:ℝ) < 4) α] with l hr hξ hN hl hc
  rw [Real.rpow_zero] at hr
  have hr' : 2 ≤ boxSize α l := by linarith only [hr,box_large ha l]
  have hN' := hN.1
  refine ⟨hr',by omega,⟨hl.1,?_,samplingCost_le hC.le hG.le α l⟩,?_⟩
  · rw [← cap_eq,inv_mul_eq_div,le_div_iff₀ (by positivity)] at hξ
    rw [xi,← mul_div_assoc,div_le_one (radius_pos _ _ _)]
    exact le_trans (le_of_eq (by ring)) hξ
  · intro lam hp hb
    refine ⟨hl.2.2 lam hp hb,?_⟩
    rw [lt_div_iff₀ (div_pos hp (cells_pos H l)),← mul_div_assoc]
    exact ((div_le_one (cells_pos H l)).mpr (hc lam hp hb)).trans_lt
      (by linarith only [Real.two_le_pi])

theorem rectangle_error (ha : 1 < α) (hu : α < 2)
    (hC : 0 < C) (hG : 0 < G) :
    ∀ᶠ l : ℝ in atTop,
      errorBudget G (boxSize α l * width α l ^ (-(α-1)/2)) (boxSize α l)
        (xi α C G l) (rounds (mass C l)) ≤ exp (-100000*mass C l) := by
  filter_upwards [scale_choice ha hu (H := 0) le_rfl hC hG 0,
    exterior_tail hC (by positivity : 0 < 33 * exp 2 * G) α] with l hl h
  have hR := box_pos α l
  have h₁ : 1 ≤ boxSize α l := by linarith [hl.1]
  have hΞ : xi α C G l ≤ 1 := by linarith [hl.2.2.1.le]
  have hw := width_pos α l
  have hW : 1 ≤ width α l := Real.one_le_exp (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
  have hw₁ := Real.rpow_le_one_of_one_le_of_nonpos hW (show -(α-1)/2 ≤ 0 by linarith)
  have hB := mul_le_of_le_one_right hR.le hw₁
  have hr : boxSize α l * width α l ^ (-(α-1)/2) ≤ boxSize α l ^ 2 :=
    hB.trans (by rw [sq]; exact le_mul_of_one_le_right hR.le h₁)
  have hΞ₀ := hl.2.2.1.pos
  refine le_trans ?_ h
  unfold errorBudget
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc
    _ ≤ exp 2 * (G * boxSize α l ^ 2 +
        16 * (2 * boxSize α l * G * boxSize α l) * 1) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hr hG.le)
        (mul_le_mul (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hB (by positivity)) (by norm_num))
            hΞ hΞ₀.le (by positivity))) (by positivity)
    _ = _ := by ring

def upperPower (α C l : ℝ) := q l ^ (2002+4*C) * width α l ^ (-2*(α-1)/5)

def weightCost (α C G H l : ℝ) := (16*H+100)*(1+l)*xi α C G l

set_option maxHeartbeats 800000 in
theorem gradient_budget (ha : 1 < α) (hu : α < 2) (hH : 0 ≤ H)
    (hC : 0 < C) (hG : 0 < G) :
    ∀ᶠ l : ℝ in atTop,
      2 * gradientUnit G (boxSize α l * width α l ^ (-(α-1)/2))
        (radius α 20 l) (boxSize α l) (rounds (mass C l)) * weightCost α C G H l ≤
        upperPower α C l := by
  let K := 4 * exp 2 * (16*H+100) * xiFactor G
  filter_upwards [low_gradient hG α C, tendsto_q.eventually_ge_atTop K,
    eventually_ge_atTop 0,lattice_room ha hu hH hC.le hG.le] with l hlow hk hl hξ
  have hR := box_pos α l
  have hw := width_pos α l
  have hd := radius_pos α 20 l
  have hq := q_pos l
  have hΞ := hξ.1
  have hm := mass_pos C l
  have hcap : 0 < cap C l := by unfold cap; positivity
  have ha' : ratio G (radius α 20 l) (rounds (mass C l)) ≤ xi α C G l :=
    (samplingCost_le hC.le hG.le α l).trans
      (mul_le_of_le_one_left hΞ.le (Real.exp_le_one_iff.mpr (by norm_num)))
  unfold gradientUnit weightCost
  calc
    _ ≤ 2 * (exp 2 * (2*boxSize α l*G*(boxSize α l * width α l ^ (-(α-1)/2))) *
          xi α C G l) * ((16*H+100)*(1+l)*xi α C G l) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ha' (by positivity)) zero_le_two) (by positivity)
    _ = (K * cap C l) * (G*(1+l)*xi α C G l * boxSize α l ^ 2 *
          width α l ^ (-(α-1)/2) / radius α 20 l) := by
      unfold K xi
      ring
    _ ≤ (q l * cap C l) * (q l ^ (2001+C*2) * width α l ^ (-2*(α-1)/5)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hk hcap.le) hlow (by positivity) (by positivity)
    _ = _ := by
      rw [upperPower,cap_eq,← mul_assoc,mul_comm (q l),← Real.rpow_add_one hq.ne',
        ← Real.rpow_add hq,show C*2+1+(2001+C*2) = 2002+4*C by ring]

theorem weight_growth (ha : 1 < α) (hu : α < 2) (hH : 0 ≤ H)
    (hlo : 0 < lo) (hC : 0 < C) (hG : 0 < G) :
    ∀ᶠ l : ℝ in atTop, ∀ {T : Type} [Nonempty T] (lam : T → ℝ),
      (∀ t, lo/l^2 ≤ lam t) → (∀ t, lam t ≤ exp ((2*H+1)*l)) →
      Summable (commonWeight (cells H l) (xi α C G l) lam) ∧
      (∑' n, commonWeight (cells H l) (xi α C G l) lam n) ≤ weightCost α C G H l := by
  filter_upwards [sample_growth ha hu hH hlo hC.le hG.le,
    eventually_gt_atTop 0] with l hs hl T hT lam hmin hmax
  have h₁ : 0 < lo/l^2 := by positivity
  have h := hs lam hmin hmax
  exact weight_sum (cells_pos H l) (fun t => h₁.trans_le (hmin t)) h.1 h.2

end GsqgSingular.PreparedOld
