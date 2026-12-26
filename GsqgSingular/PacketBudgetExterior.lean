/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetLattice

@[expose] public section

/-!
# Exterior remainders on the common lattice

The order of a strip is chosen before its input paths. For each
fixed derivative count all derivatives needed in the Taylor estimate
are below twice this order. Neither the number of lattice points nor
the spacing appears in the final remainder bound.
-/

noncomputable section
namespace GsqgSingular.PacketBudget

open Real Filter StripTimes

theorem rounds_large {C : ℝ} (hC : 0 < C) (m : ℕ) :
    ∀ᶠ l : ℝ in atTop,
      m+2 ≤ rounds (mass C l) ∧ rounds (mass C l)+m+2 ≤ 2*rounds (mass C l) := by
  filter_upwards [(tendsto_mass hC).eventually_ge_atTop ((m:ℝ)+2)] with l h
  have h₀ : m+2 ≤ rounds (mass C l) := by
    have h₁ : (m:ℝ)+2 ≤ (rounds (mass C l) : ℝ) := by
      linarith only [h,rounds_ge (mass C l),mass_pos C l]
    exact_mod_cast h₁
  exact ⟨h₀, by omega⟩

theorem taylor_factor {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ exp (-2)) (N i j : ℕ) :
    a^(N+1+i) * (3/2:ℝ)^(N+1-j) / (Nat.factorial (N+1-j):ℝ) ≤ exp (-(N:ℝ)) := by
  have hf : (1:ℝ) ≤ (Nat.factorial (N+1-j) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (N+1-j)
  have h₁ : a^(N+1+i) ≤ exp (-2)^(N+1) :=
    (pow_le_pow_left₀ ha hb _).trans
      (pow_le_pow_of_le_one (exp_pos _).le (Real.exp_le_one_iff.mpr (by norm_num))
        (Nat.le_add_right _ _))
  have h₂ : (3/2:ℝ)^(N+1-j) ≤ exp 1^(N+1) :=
    (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1] : (3:ℝ)/2 ≤ exp 1)
      _).trans (pow_le_pow_right₀ (Real.one_le_exp zero_le_one) (Nat.sub_le _ _))
  refine (div_le_self (by positivity) hf).trans
    ((mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans ?_)
  rw [← Real.exp_natCast_mul,← Real.exp_natCast_mul,← Real.exp_add,Real.exp_le_exp]
  push_cast
  linarith

theorem taylor_remainder {α C G : ℝ} (ha : 1 < α) (hu : α < 2)
    (hC : 0 < C) (hG : 0 < G) :
    ∀ᶠ l : ℝ in atTop, ∀ i j : ℕ,
      let a := samplingCost α C G l
      let N := rounds (mass C l)
      G * boxSize α l * width α l ^ (-(α-1)/2) *
        (a^(N+1+i) * (3/2:ℝ)^(N+1-j) / (Nat.factorial (N+1-j):ℝ))
        ≤ exp (-50000 * mass C l) := by
  filter_upwards [box_growth hG α,power_absorbed 1 1 hC,
    lattice_room ha hu (H := 0) le_rfl hC.le hG.le] with l hb hq hξ i j
  have h₀ : 0 ≤ samplingCost α C G l := by
    unfold samplingCost
    exact div_nonneg (by positivity) (radius_pos _ _ _).le
  have h₁ := (samplingCost_le hC.le hG.le α l).trans
    (mul_le_of_le_one_right (exp_pos _).le hξ.2.1)
  have hw : 1 ≤ width α l := Real.one_le_exp (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
  have hw₁ := Real.rpow_le_one_of_one_le_of_nonpos hw (show -(α-1)/2 ≤ 0 by linarith)
  have hp := (mul_le_of_le_one_right (mul_pos hG (box_pos α l)).le hw₁).trans hb
  rw [one_mul,Real.rpow_one] at hq
  change l ≤ mass C l at hq
  dsimp only
  refine (mul_le_mul hp (taylor_factor h₀ h₁ _ i j) (by positivity)
    (exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [hq,rounds_ge (mass C l),mass_pos C l]

/-- The input profile may use any frequency within the full early
range. The sum is over a whole ray of high modes. -/
theorem discarded_ray {α H C G : ℝ} (ha : 1 < α) (hu : α < 2)
    (hH : 0 ≤ H) (hC : 0 < C) (hG : 0 < G) (b : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ lam : ℝ, 0 < lam → lam ≤ exp ((2*H+1)*l) →
      let f := latticeTail (xi α C G l) (lam/(cells H l : ℝ)) (samplingCost α C G l)
        b (rounds (mass C l))
      Summable f ∧ G * boxSize α l ^ 2 * ∑' n, f n ≤ exp (-100000 * mass C l) := by
  filter_upwards [lattice_room ha hu hH hC.le hG.le,rounds_large hC b,
    exterior_tail hC (by positivity : 0 < G * (2^b * 2)) α]
    with l hξ hN ht lam hp hlam
  have h₀ : 0 ≤ samplingCost α C G l := by
    unfold samplingCost
    exact div_nonneg (by positivity) (radius_pos _ _ _).le
  obtain ⟨hs,hv⟩ := lattice_tail hξ.1 hξ.2.1 (div_pos hp (cells_pos H l))
    (hξ.2.2 lam hp hlam) h₀ (samplingCost_le hC.le hG.le α l) hN.1
  have h := hv.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hξ.2.1 (by norm_num : (0:ℝ) ≤ 2)) (by positivity))
  refine ⟨hs,(mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ G*boxSize α l^2)).trans ?_⟩
  exact le_trans (le_of_eq (by ring)) ht

/-- The power of D after summing low modes is strictly negative for
every α>1. The sum can include the zero mode. -/
theorem low_gradient {G : ℝ} (hG : 0 < G) (α C : ℝ) :
    ∀ᶠ l : ℝ in atTop,
      G * (1+l) * xi α C G l * boxSize α l ^ 2 *
        width α l ^ (-(α-1)/2) / radius α 20 l ≤
      q l ^ (2001 + C*2) * width α l ^ (-2*(α-1)/5) := by
  filter_upwards [eventually_ge_atTop 1,power_absorbed (2*G*xiFactor G) 1 zero_lt_one]
    with l hl h
  have hq := q_pos l
  have hf := zero_lt_one.trans_le (xiFactor_ge hG.le)
  have hw := width_pos α l
  have hr := radius_pos α 20 l
  rw [Real.rpow_one,Real.rpow_one] at h
  have hv : G*(1+l)*xiFactor G ≤ q l := by
    linarith only [h,mul_le_mul_of_nonneg_right hl (mul_pos hG hf).le]
  calc
    _ = (G*(1+l)*xiFactor G) * (cap C l * (q l ^ (1000:ℝ))^2 *
        ((width α l / radius α 20 l)^2 * width α l ^ (-(α-1)/2))) := by
      rw [xi,boxSize]
      ring
    _ ≤ q l * (cap C l * (q l ^ (1000:ℝ))^2 *
        ((width α l / radius α 20 l)^2 * width α l ^ (-(α-1)/2))) := by
      unfold cap
      exact mul_le_mul_of_nonneg_right hv (by positivity)
    _ = _ := by
      rw [exterior_identity,cap_eq,← Real.rpow_two,← Real.rpow_mul hq.le,
        ← Real.rpow_add hq,← mul_assoc, mul_comm (q l),← Real.rpow_add_one hq.ne',
        show C*2+1000*2+1 = 2001 + C*2 by ring]

theorem gradient_small {α : ℝ} (ha : 1 < α) (P : ℝ) :
    ∀ᶠ l : ℝ in atTop, q l ^ P * width α l ^ (-2*(α-1)/5) ≤ epsilon l ^ 3 := by
  have h := (width_little_o (zero_lt_one.trans ha)
    (show 0 < 2*(α-1)/5 by linarith) P 3).def zero_lt_one
  filter_upwards [h] with l hl
  change ‖q l ^ P * width α l ^ (-(2*(α-1)/5))‖ ≤ 1 * ‖epsilon l ^ (3:ℝ)‖ at hl
  have hw := width_pos α l
  have hq := q_pos l
  have he := epsilon_pos l
  rwa [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul,
    show -(2*(α-1)/5) = -2*(α-1)/5 by ring,
    show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast] at hl
end GsqgSingular.PacketBudget
