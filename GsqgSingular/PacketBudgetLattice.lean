/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetLatticeSum
public import GsqgSingular.PacketBudgetScale

@[expose] public section

/-!
# One lattice for the two clocks

Choose the lattice before seeing a path. Its step is below the
exterior cutoff throughout the first time interval, and the physical
box fits with any fixed margin. The filter constant is explicit.
-/

noncomputable section
namespace GsqgSingular.PacketBudget

open Real Filter StripTimes

def boxSize (α l : ℝ) : ℝ := width α l * q l ^ (1000:ℝ)
def cells (H l : ℝ) : ℕ := ⌈exp ((4*H+20)*l)⌉₊
def xiFactor (G : ℝ) := 1 + exp 2 * (4*G*100005^2)
def xi (α C G l : ℝ) : ℝ := xiFactor G * cap C l / radius α 20 l
def samplingCost (α C G l : ℝ) :=
  4*G * (rounds (mass C l) : ℝ)^2 / radius α 20 l

theorem box_pos (α l : ℝ) : 0 < boxSize α l :=
  mul_pos (width_pos _ _) (Real.rpow_pos_of_pos (q_pos _) _)

theorem cells_pos (H l : ℝ) : 0 < (cells H l : ℝ) :=
  (exp_pos _).trans_le (Nat.le_ceil (exp ((4*H+20)*l)))

theorem box_large {α : ℝ} (ha : 1 < α) (l : ℝ) :
    radius α 20 l ≤ boxSize α l := by
  have hD : 1 ≤ width α l := Real.one_le_exp (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
  exact (Real.rpow_le_self_of_one_le hD (show 1-(α-1)/20 ≤ 1 by linarith)).trans
    (le_mul_of_one_le_right (width_pos α l).le
      (Real.one_le_rpow (q_ge_one l) (by norm_num : (0:ℝ)≤1000)))

theorem box_growth {G : ℝ} (hG : 0 < G) (α : ℝ) :
    ∀ᶠ l : ℝ in atTop, G * boxSize α l ≤ exp l := by
  filter_upwards [log_losses (log G) 1000 (α/100) zero_lt_one
    (by norm_num : (1:ℝ)/2 < 1) zero_lt_one] with l h
  rw [← Real.log_le_log_iff (mul_pos hG (box_pos α l)) (exp_pos _),
    Real.log_mul hG.ne' (box_pos _ _).ne',Real.log_exp,boxSize,
    Real.log_mul (width_pos _ _).ne' (Real.rpow_pos_of_pos (q_pos _) _).ne',
    Real.log_rpow (q_pos _),width,Real.log_exp,Real.sqrt_eq_rpow]
  rw [one_mul,Real.rpow_one] at h
  linarith only [h]

theorem cell_room {H G : ℝ} (hH : 0 ≤ H) (hG : 0 < G) (α : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ lam : ℝ, 0 < lam → lam ≤ exp ((2*H+1)*l) →
      G * boxSize α l * lam ≤ (cells H l : ℝ) := by
  filter_upwards [box_growth hG α,eventually_ge_atTop 0] with l hb hl lam hp h
  refine (mul_le_mul hb h hp.le (exp_pos _).le).trans (le_trans ?_ (Nat.le_ceil _))
  rw [← Real.exp_add,Real.exp_le_exp]
  nlinarith

theorem xiFactor_ge {G : ℝ} (hG : 0 ≤ G) : 1 ≤ xiFactor G := by
  exact le_add_of_nonneg_right (by positivity)

theorem samplingCost_le {C G : ℝ} (hC : 0 ≤ C) (hG : 0 ≤ G) (α l : ℝ) :
    samplingCost α C G l ≤ exp (-2)*xi α C G l := by
  have hM := mass_ge hC l
  have hn : (rounds (mass C l) : ℝ) ≤ 100005 * mass C l := by
    linarith only [rounds_le hM]
  have hf : 4*G*100005^2 ≤ exp (-2) * xiFactor G := by
    rw [xiFactor,Real.exp_neg,inv_mul_eq_div,le_div_iff₀ (exp_pos _)]
    linarith
  rw [samplingCost,xi,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (radius_pos _ _ _).le
  calc
    _ ≤ 4*G*(100005*mass C l)^2 := by gcongr
    _ = (4*G*100005^2)*cap C l := by unfold cap; ring
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hf (sq_nonneg _)

theorem lattice_room {α H C G : ℝ} (ha : 1 < α) (hu : α < 2)
    (hH : 0 ≤ H) (hC : 0 ≤ C) (hG : 0 ≤ G) :
    ∀ᶠ l : ℝ in atTop, 0 < xi α C G l ∧ xi α C G l ≤ 1 ∧
      ∀ lam : ℝ, 0 < lam → lam ≤ exp ((2*H+1)*l) →
        lam / (cells H l : ℝ) ≤ xi α C G l := by
  have hf := zero_lt_one.trans_le (xiFactor_ge hG)
  filter_upwards [cell_room hH zero_lt_one α,
    radius_large (zero_lt_one.trans ha) hu (by norm_num : (1:ℝ) ≤ 20)
      (inv_pos.mpr hf) (C*2)] with l h hξ
  have hR := radius_pos α 20 l
  have hm : 1 ≤ xiFactor G * cap C l :=
    one_le_mul_of_one_le_of_one_le (xiFactor_ge hG) (one_le_pow₀ (mass_ge hC l))
  rw [← cap_eq,inv_mul_eq_div,le_div_iff₀ hf,mul_comm] at hξ
  refine ⟨div_pos (zero_lt_one.trans_le hm) hR,(div_le_one hR).mpr hξ,?_⟩
  intro lam hp hlam
  have hb := h lam hp hlam
  rw [one_mul,mul_comm] at hb
  rw [xi,div_le_div_iff₀ (cells_pos H l) hR]
  exact (mul_le_mul_of_nonneg_left (box_large ha l) hp.le).trans
    (hb.trans (le_mul_of_one_le_left (cells_pos H l).le hm))

theorem exterior_tail {C G : ℝ} (hC : 0 < C) (hG : 0 < G) (α : ℝ) :
    ∀ᶠ l : ℝ in atTop,
      G * boxSize α l ^ 2 * exp (-2*(rounds (mass C l):ℝ)) ≤ exp (-100000 * mass C l) := by
  filter_upwards [box_growth hG α,box_growth zero_lt_one α,power_absorbed 1 1 hC]
    with l h₁ h₂ h₃
  rw [one_mul] at h₂
  rw [one_mul,Real.rpow_one] at h₃
  change l ≤ mass C l at h₃
  have h := mul_le_mul h₁ h₂ (box_pos _ _).le (exp_pos _).le
  rw [mul_assoc,← sq] at h
  refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [h₃,rounds_ge (mass C l),mass_pos C l]
end GsqgSingular.PacketBudget
