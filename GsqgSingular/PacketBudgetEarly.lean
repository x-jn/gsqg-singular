/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetSource

@[expose] public section

/-!
# Early weighted energy and first-contact margins

The main gain uses α−1 ≤ α/2 and π ≥ 1. The Sobolev order m in
the early energy may be arbitrarily large but is fixed before its
threshold is chosen.
-/

noncomputable section
namespace GsqgSingular.PacketBudget

open Real Filter StripTimes

/-- π can be large. Absorb its full q-th power before applying the
smallness of the clock speed. -/
theorem early_gain {α l H Q p v ν F : ℝ}
    (ha : 1 < α) (hu : α < 2) (hl : 0 < l) (hp : 0 ≤ p) (hv : 1 ≤ v)
    (hq : 0 < Q) (hf : 0 ≤ F) (hh : 0 ≤ H)
    (hH : H ≤ Q^(3:ℝ)) (hF : F * l^α ≤ Q) (hscale : p*v ≤ l^2)
    (hspeed : ν ≤ H*F*Q^(-1005:ℝ) * p^(α/2)) :
    ν * v^(α-1) ≤ Q^(-1001:ℝ) := by
  have hr := Real.rpow_le_rpow_of_exponent_le hv (show α-1 ≤ α/2 by linarith)
  have h : p^(α/2)*v^(α-1) ≤ l^α := by
    refine (mul_le_mul_of_nonneg_left hr (Real.rpow_nonneg hp _)).trans ?_
    rw [← Real.mul_rpow hp (zero_le_one.trans hv)]
    refine (Real.rpow_le_rpow (mul_nonneg hp (zero_le_one.trans hv)) hscale
      (show 0 ≤ α/2 by linarith)).trans ?_
    rw [← Real.rpow_two, ← Real.rpow_mul hl.le, show 2 * (α/2) = α by ring]
  calc
    _ ≤ H*F*Q^(-1005:ℝ)*p^(α/2)*v^(α-1) :=
      mul_le_mul_of_nonneg_right hspeed (Real.rpow_nonneg (zero_le_one.trans hv) _)
    _ ≤ H*F*Q^(-1005:ℝ)*l^α := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    _ = H * (F*l^α) * Q^(-1005:ℝ) := by ring
    _ ≤ Q^(3:ℝ)*Q*Q^(-1005:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hH hF (by positivity) (by positivity)) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add_one hq.ne', ← Real.rpow_add hq]
      norm_num

/-- The exact expression for a_m, without its fixed order constant. -/
def earlyLinear (α l ν v : ℝ) (m : ℕ) :=
  q l ^ (3:ℝ) / q l ^ (5:ℝ) +
  q l ^ (5:ℝ) * l^(2*m) * (ν + epsilon l) +
  l^(2*m) * ν * (q l ^ (5:ℝ)*v)^(α-1)

theorem early_linear {α ν v l : ℝ} {m : ℕ}
    (ha : 1 < α) (hu : α < 2) (hl : 0 < l) (hv : 1 ≤ v) (hν : 0 ≤ ν)
    (hm : l^(2*m) ≤ q l) (he : epsilon l ≤ q l ^ (-1001:ℝ))
    (hνv : ν * v^(α-1) ≤ q l ^ (-1001:ℝ)) :
    earlyLinear α l ν v m ≤ 4*q l ^ (-2:ℝ) := by
  have hq := q_pos l
  have hQ := q_ge_one l
  have hν' := (le_mul_of_one_le_right hν (Real.one_le_rpow hv (sub_nonneg.mpr ha.le))).trans hνv
  have hN := Real.one_le_rpow hQ (show (0:ℝ) ≤ 5 by norm_num)
  have hsmall : q l ^ (5:ℝ)*q l*q l ^ (-1001:ℝ) ≤ q l ^ (-2:ℝ) := by
    rw [← Real.rpow_add_one hq.ne', ← Real.rpow_add hq]
    exact Real.rpow_le_rpow_of_exponent_le hQ (by norm_num)
  have h₁ : q l ^ (3:ℝ) / q l ^ (5:ℝ) = q l ^ (-2:ℝ) := by
    rw [← Real.rpow_sub hq]
    norm_num
  have h₂ : q l ^ (5:ℝ)*l^(2*m)*(ν + epsilon l) ≤ 2*q l ^ (-2:ℝ) := by
    have he₀ := epsilon_pos l
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hm (by positivity)) (add_le_add hν' he)
      (by positivity) (by positivity)).trans ?_
    linarith only [hsmall]
  have h₃ : l^(2*m)*ν*(q l ^ (5:ℝ)*v)^(α-1) ≤ q l ^ (-2:ℝ) := by
    have hv₀ := zero_lt_one.trans_le hv
    rw [Real.mul_rpow (by positivity) hv₀.le]
    have hpow := Real.rpow_le_self_of_one_le hN (show α-1 ≤ 1 by linarith)
    calc
      _ = (q l ^ (5:ℝ))^(α-1) * l^(2*m) * (ν*v^(α-1)) := by ring
      _ ≤ _ := (mul_le_mul (mul_le_mul hpow hm (by positivity) (by positivity)) hνv
        (by positivity) (by positivity)).trans hsmall
  unfold earlyLinear
  linarith only [h₁,h₂,h₃]

/-- Uniform in the clock and in the prefix length. For integration,
T times the pointwise majorant already suffices. -/
theorem early_linear_budget {α G : ℝ} (ha : 1 < α) (hu : α < 2)
    (hG : 0 ≤ G) (m : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ ν v T : ℝ, 0 ≤ ν → 1 ≤ v → 0 ≤ T →
      T ≤ nextScale l ^ 40 → ν * v^(α-1) ≤ q l ^ (-1001:ℝ) →
      T * (G * earlyLinear α l ν v m) ≤ (q l)⁻¹ := by
  filter_upwards [eventually_gt_atTop 0, power_absorbed 1 ((2*m:ℕ):ℝ) zero_lt_one,
    power_absorbed (4*G) (5/4*40) zero_lt_one,
    strip_comparisons (zero_lt_one.trans ha) zero_lt_one 1001 1] with l hl hm hT he
  intro ν v T hν hv ht htime hg
  have hq := q_pos l
  rw [Real.rpow_natCast,one_mul,Real.rpow_one] at hm
  rw [Real.rpow_mul hl.le,Real.rpow_one, show (40:ℝ) = ((40:ℕ):ℝ) by norm_num,
    Real.rpow_natCast] at hT
  have h := early_linear ha hu hl hv hν hm he.2.2.1 hg
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hG) ht).trans ?_
  calc
    _ = (4*G*T)*q l ^ (-2:ℝ) := by ring
    _ ≤ q l * q l ^ (-2:ℝ) :=
      mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left htime (by positivity)).trans hT) (by positivity)
    _ = _ := by rw [mul_comm, ← Real.rpow_add_one hq.ne',
      show (-2:ℝ)+1 = -1 by norm_num, Real.rpow_neg_one]

theorem precursor_cost {η c : ℝ} (hc : 0 < c) (hη : 0 < η) (A B : ℝ) :
    ∀ᶠ l : ℝ in atTop, q l ^ A * exp (B*l) * exp (-c*nextScale l) ≤ η := by
  have h := (exponential_little_o A B hc).def hη
  filter_upwards [h] with l hl
  have hp := q_pos l
  change ‖q l ^ A * exp (B*l)‖ ≤ η * ‖exp (c*nextScale l)‖ at hl
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hl
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  exact hl

theorem early_margin {c : ℝ} (hc : 0 < c) (A B : ℝ) :
    ∀ᶠ l : ℝ in atTop,
      let Z := q l ^ A * exp (B*l)
      let b := exp (-(3*c/4)*nextScale l)
      Z * exp (-c*nextScale l) ≤ b / 2 ∧
      2 * (q l)⁻¹ + 4 * b * Z < 1 ∧
      2 * b * Z ≤ exp (-(c/2)*nextScale l) := by
  filter_upwards [tendsto_q.eventually_ge_atTop 8,
    precursor_cost (show 0 < c/4 by positivity) (by norm_num : (0:ℝ) < 1/2) A B,
    precursor_cost (show 0 < 3*c/4 by positivity) (by norm_num : (0:ℝ)<1/8) A B]
    with l hq h₁ h₂
  dsimp only
  refine ⟨?_,?_,?_⟩
  · have h := mul_le_mul_of_nonneg_right h₁ (exp_pos (-(3*c/4)*nextScale l)).le
    rw [mul_assoc (q l ^ A * exp (B*l)), ← Real.exp_add,
      show -(c/4)*nextScale l + -(3*c/4)*nextScale l = -c*nextScale l by ring] at h
    linarith only [h]
  · have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<8) hq
    rw [one_div (q l)] at h
    linarith only [h,h₂]
  · have h := mul_le_mul_of_nonneg_right h₁ (exp_pos (-(c/2)*nextScale l)).le
    rw [mul_assoc (q l ^ A * exp (B*l)), ← Real.exp_add,
      show -(c/4)*nextScale l + -(c/2)*nextScale l = -(3*c/4)*nextScale l by ring] at h
    linarith only [h]

theorem early_contact {E b Q Z : ℝ} (hb : 0 < b)
    (hsmall : 2 * Q⁻¹ + 4*b*Z < 1)
    (hE : E ≤ b + Q⁻¹*(2*b) + Z*(2*b)^2) : E < 2*b := by
  linarith only [hE,mul_lt_mul_of_pos_right hsmall hb]

end GsqgSingular.PacketBudget
