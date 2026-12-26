/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetSource

@[expose] public section

/-!
# Weighted and physical bounds for a compact packet

The term Q^P r_e in a jet weight must be compared before cancelling
r₀ r, since at the left endpoint r = r_e it may exceed the other
term in that weight. All statements are uniform over the late interval.
-/

noncomputable section
namespace GsqgSingular.PacketBudget

open Real Filter StripTimes

theorem neg_power_small {η C a : ℝ} (hC : 0 < C) (hη : 0 < η) (ha : 0 < a) (m : ℝ) :
    ∀ᶠ l : ℝ in atTop, C * q l ^ (-a) ≤ η * nextScale l ^ (-m) := by
  filter_upwards [tendsto_next.eventually_gt_atTop 0,
    (polynomial_little_o m ha).def (show 0 < η/C by positivity)] with l hl h
  have hq := q_pos l
  change ‖nextScale l ^ m‖ ≤ (η/C) * ‖q l ^ a‖ at h
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    div_mul_eq_mul_div, le_div_iff₀ hC] at h
  rw [Real.rpow_neg hq.le, Real.rpow_neg hl.le, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h]

theorem eps_small {η : ℝ} (hη : 0 < η) (A : ℝ) :
    ∀ᶠ l : ℝ in atTop, q l ^ A * epsilon l ≤ η := by
  filter_upwards [(epsilon_little_o A zero_lt_one).def hη] with l h
  have hq := q_pos l
  have he := epsilon_pos l
  change ‖q l ^ A * epsilon l ^ (1:ℝ)‖ ≤ η * ‖(1:ℝ)‖ at h
  rwa [Real.rpow_one, Real.norm_of_nonneg (by positivity), norm_one, mul_one] at h

theorem jet_square {L A Q r r₀ rₑ : ℝ} (hL : 1 ≤ L) (hA : 0 ≤ A)
    (hr : 0 < rₑ) (hlo : rₑ ≤ r) (hhi : r ≤ r₀) (he : Q^2*rₑ ≤ r₀) :
    (L^A*r + Q*rₑ)^2 ≤ 4*L^(2*A)*r₀*r := by
  have hLp := zero_lt_one.trans_le hL
  have h := hr.trans_le hlo
  have h₁ : (L^A*r)^2 ≤ (L^A)^2 * r₀*r := by
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_left hhi
      (mul_nonneg (sq_nonneg (L^A)) h.le)]
  have h₂ : (Q*rₑ)^2 ≤ (L^A)^2 * r₀*r := by
    have h₀ := h.trans_le hhi
    have hm : 1 ≤ (L^A)^2 := one_le_pow₀ (Real.one_le_rpow hL hA)
    refine le_trans ?_ (show r₀*r ≤ (L^A)^2*r₀*r from
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left h₀.le hm) h.le)
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_right he hr.le, mul_le_mul_of_nonneg_left hlo h₀.le]
  rw [mul_comm 2 A, Real.rpow_mul hLp.le, Real.rpow_two]
  linarith only [h₁,h₂,sq_nonneg (L^A*r-Q*rₑ)]

theorem nonlinear_loss {A B c G : ℝ} (hA : 0 ≤ A) (hB : B = 10*(A+100))
    (hc : 0 < c) (hG : 0 ≤ G) (P : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ r : ℝ, edge c l ≤ r → r ≤ start l →
      G * nextScale l ^ (-B) *
        (nextScale l ^ A * r + q l ^ P * edge c l)^2 / (start l * r) ≤
        nextScale l ^ (-70:ℝ) := by
  filter_upwards [tendsto_next.eventually_ge_atTop 1, linear_decay hc (P*2),
    tendsto_next.eventually (power_small (4*G) (show 2*A-B < -70 by linarith) zero_lt_one)]
    with l hL h₁ h₂ r hlo hhi
  have hp := zero_lt_one.trans_le hL
  have hs : 0 < start l := Real.rpow_pos_of_pos hp _
  have he : 0 < edge c l := mul_pos hs (exp_pos _)
  have hr := he.trans_le hlo
  have hq := q_pos l
  have hx : epsilon l ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (Real.rpow_pos_of_pos hp (1/15:ℝ)).le)
  have h₃ : (q l ^ P)^2 * edge c l ≤ start l := by
    rw [Real.rpow_mul hq.le, Real.rpow_two] at h₁
    have ht := h₁.trans (pow_le_one₀ (epsilon_pos l).le hx)
    unfold edge
    linarith only [mul_le_mul_of_nonneg_right ht hs.le]
  have hj := jet_square hL hA he hlo hhi h₃
  rw [one_mul, sub_eq_add_neg, Real.rpow_add hp] at h₂
  rw [div_le_iff₀ (mul_pos hs hr)]
  linarith only [mul_le_mul_of_nonneg_left hj
    (mul_nonneg hG (Real.rpow_pos_of_pos hp (-B)).le),
    mul_le_mul_of_nonneg_right h₂ (mul_pos hs hr).le]

theorem cutoff_loss {α : ℝ} (ha : 0 < α) (hu : α < 2) (P : ℝ) :
    ∀ᶠ l : ℝ in atTop, q l ^ P / radius α 30 l ≤ q l ^ (-1/4:ℝ) := by
  filter_upwards [radius_large ha hu (by norm_num : (1:ℝ)≤30) zero_lt_one (P+1/4)]
    with l h
  have hq := q_pos l
  rw [one_mul, Real.rpow_add hq] at h
  rw [show (-1/4:ℝ) = -(1/4) by ring, Real.rpow_neg hq.le, ← one_div,
    div_le_div_iff₀ (radius_pos _ _ _) (by positivity), one_mul]
  exact h

/-- Spatial error in the central part of the packet. The four costs
are the correction, finite carrier, moving mode and cutoff derivative.
Only the two terms outside the factor r need the early exponential. -/
theorem central_budget {α A B c G : ℝ} (ha : 1 < α) (hu : α < 2)
    (hA : 0 ≤ A) (hB : B = 10*(A+100)) (hc : 0 < c) (hG : 0 < G) (P : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ r : ℝ, 0 ≤ r →
      G * ((nextScale l^(A-B) + nextScale l^(-76:ℝ) +
        q l ^ (-1/4:ℝ) + q l ^ P / radius α 30 l)*r +
        q l ^ P * (edge c l + epsilon l ^ 3)) ≤
      nextScale l ^ (-75:ℝ)*r + epsilon l ^ 2 := by
  filter_upwards [tendsto_next.eventually (derivative_slack (2*G) hA hB),
    neg_power_small hG (by norm_num : (0:ℝ)<1/4) (by norm_num : (0:ℝ)<1/4) 75,
    cutoff_loss (zero_lt_one.trans ha) hu P,
    edge_bounds hc (show c < (4*c)/2 by linarith),
    eps_small (by positivity : (0:ℝ)<1/(2*G)) P]
    with l hl hq hd he hε r hr
  have hv := he.2.2.2.2.1
  have hs := mul_le_mul_of_nonneg_left hv (mul_pos hG (Real.rpow_pos_of_pos (q_pos l) P)).le
  rw [show (-1/4:ℝ) = -(1/4) by ring] at hd ⊢
  have hi := (le_div_iff₀ (by positivity : 0 < 2*G)).mp hε
  linarith only [mul_le_mul_of_nonneg_right hl.1 hr, mul_le_mul_of_nonneg_right hq hr,
    mul_le_mul_of_nonneg_left hd (mul_nonneg hG.le hr),
    hs, mul_le_mul_of_nonneg_right hi (sq_nonneg (epsilon l))]

theorem lipschitz_budget {α c C G : ℝ} (ha : 1 < α) (hu : α < 2)
    (hc : 0 < c) (hC : 0 < C) (hG : 0 ≤ G) (P : ℝ) :
    ∀ᶠ l : ℝ in atTop,
      let L := nextScale l
      G * (L^(-1:ℝ) * (1 + L^(5:ℝ)*exp (-c*√(radius α 30 l))) +
        L^(-12:ℝ) + L^(-37:ℝ) + L^(-70:ℝ) + q l ^ P * epsilon l) ≤ 6*G/L := by
  filter_upwards [tendsto_next.eventually_ge_atTop 1,
    (polynomial_little_o 5 zero_lt_one).def zero_lt_one,
    (polynomial_little_o 1 zero_lt_one).def zero_lt_one,
    gevrey_decay (zero_lt_one.trans ha) hu (by norm_num : (1:ℝ) ≤ 30) hc zero_lt_one C,
    fixed_loss hC zero_lt_one 1, eps_small zero_lt_one (P+1)]
    with l hL h₅ h₁ hcut hM hsmall
  dsimp only
  have hp := zero_lt_one.trans_le hL
  have hq := q_pos l
  have he := epsilon_pos l
  have pow {x : ℝ} (h : ‖nextScale l ^ x‖ ≤ 1 * ‖q l ^ (1:ℝ)‖) :
      nextScale l ^ x ≤ q l := by
    rwa [Real.rpow_one, one_mul, Real.norm_of_nonneg (Real.rpow_pos_of_pos hp _).le,
      Real.norm_of_nonneg hq.le] at h
  rw [Real.rpow_one, one_mul] at hM
  rw [neg_one_mul, Real.exp_neg] at hcut
  have htail := mul_le_mul (pow h₅ |>.trans hM) hcut (exp_pos _).le (exp_pos _).le
  rw [mul_inv_cancel₀ (exp_pos _).ne'] at htail
  have h₀ : q l ^ P * epsilon l ≤ (nextScale l)⁻¹ := by
    have hk := pow h₁
    rw [Real.rpow_one] at hk
    rw [← one_div, le_div_iff₀ hp]
    rw [Real.rpow_add_one hq.ne'] at hsmall
    linarith only [hsmall, mul_le_mul_of_nonneg_left hk (mul_pos (Real.rpow_pos_of_pos hq P) he).le]
  have hs {x : ℝ} (h : x ≤ -1) : nextScale l ^ x ≤ (nextScale l)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL h
  rw [Real.rpow_neg_one, div_eq_mul_inv]
  refine le_trans ?_ (show G * (6*(nextScale l)⁻¹) ≤ _ by exact le_of_eq (by ring))
  apply mul_le_mul_of_nonneg_left _ hG
  linarith only [h₀, hs (by norm_num : (-12:ℝ)≤-1), hs (by norm_num : (-37:ℝ)≤-1),
    hs (by norm_num : (-70:ℝ)≤-1), mul_le_mul_of_nonneg_left htail (inv_pos.mpr hp).le]

end GsqgSingular.PacketBudget
