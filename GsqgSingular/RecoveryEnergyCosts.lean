/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RecoveryEnergyKernel

@[expose] public section

/-!
# Room and error budgets on the physical interval

The quarter-power of the local cutoff dominates every fixed polynomial
in Q. The hypotheses on m and the shear constant are uniform in the
number of layers.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.RecoveryEnergy
open Scales LayerScale FrameChain SmoothStability SmoothLimit FiniteHistory
open Schauder (Window)
open TrialUpdate

namespace Geometry
open Real

variable {α b c d m k : ℝ} {i : ℕ}

def tiny (b : ℝ) (i : ℕ) := (Q b (i+1)^2)⁻¹

theorem tiny_pos (b : ℝ) (i : ℕ) : 0 < tiny b i :=
  inv_pos.mpr (pow_pos (Q_pos _ _) _)

theorem tiny_le_one (b : ℝ) (i : ℕ) : tiny b i ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_Q _ _))

theorem Qlarge (hb : 1 ≤ b) (i : ℕ) : b ≤ Q b i := by
  have hb' : 0 < b := by linarith
  refine le_trans ?_ ((Q_strictMono hb').monotone (Nat.zero_le i))
  rw [Q_zero]
  exact (show b ≤ b^2 + 1 by nlinarith).trans (Real.add_one_le_exp _)

theorem tiny_time (hb : 800 ≤ b) (i : ℕ) :
    T b * (4 * tiny b i) ≤ 1/200 := by
  have hq := hb.trans (Qlarge (by linarith : 1 ≤ b) (i+1))
  have hp := Q_pos b (i+1)
  refine (mul_le_mul_of_nonneg_right (GlobalEnergy.time_le_Q (by linarith) (i+1))
    (mul_nonneg (by norm_num) (tiny_pos b i).le)).trans ?_
  rw [tiny]
  field_simp
  linarith only [hq]

theorem width_wins (ha : 0 < α) (hc : 0 < c) (hd : 0 < d) (k : ℕ) :
    ∀ᶠ b : ℝ in atTop, ∀ i, d * Q b (i+1)^k ≤ localWidth α b i ^ c := by
  filter_upwards [uniform_log_cost (p := 1/2) (q := 0) (by norm_num) (by norm_num)
    (by positivity : 0 < c * (α/100)) (log d) 0 (k*(25/16)) 0] with b h
  intro i
  have hp := Q_pos b (i+1)
  rw [← Real.log_le_log_iff (by positivity)
    (Real.rpow_pos_of_pos (localWidth_pos _ _ _) _),log_mul hd.ne' (pow_pos hp k).ne',
    log_pow,log_Q,log_L_succ,log_rpow (localWidth_pos _ _ _),localWidth,log_exp,
    Real.sqrt_eq_rpow]
  linarith only [h i]

theorem cutoff_wins (ha : 1 < α) (hu : α < 2) (hc : 0 < c) (hd : 0 < d) (k : ℕ) :
    ∀ᶠ b : ℝ in atTop, ∀ i, d * Q b (i+1)^k ≤ localCut α b i ^ c := by
  have hx : 0 < (1 - (α-1)/20) * c := mul_pos (by linarith) hc
  filter_upwards [width_wins (zero_lt_one.trans ha) hx hd k] with b h
  intro i
  rw [localCut,← Real.rpow_mul (localWidth_pos _ _ _).le]
  exact h i

theorem cutoff_one (ha : 1 < α) (hu : α < 2) (b : ℝ) (i : ℕ) :
    1 ≤ localCut α b i := by
  have := zero_lt_one.trans ha
  exact Real.one_le_rpow (Real.one_le_exp (by positivity)) (by linarith : 0 ≤ 1-(α-1)/20)

theorem cutoff_room (ha : 1 < α) (hu : α < 2) :
    ∀ᶠ b : ℝ in atTop, ∀ i, ∀ x : Point, |x.1| < localZone α b i → |x.2| < 13/20 →
      ‖x‖ + 2 * localCut α b i ≤ 2 * localWidth α b i := by
  filter_upwards [width_wins (zero_lt_one.trans ha) (by linarith : 0 < (α-1)/20)
    (by norm_num : (0:ℝ) < 2) 0] with b h
  intro i x hx hy
  have hg : 2*localCut α b i ≤ localWidth α b i := by
    have h' : 2 ≤ localWidth α b i ^ ((α-1)/20) := by simpa using h i
    refine (mul_le_mul_of_nonneg_right h' (localCut_pos α b i).le).trans_eq ?_
    rw [localCut,← Real.rpow_add (localWidth_pos _ _ _),
      show (α-1)/20 + (1-(α-1)/20) = 1 by ring,Real.rpow_one]
  have hx' : |x.1| ≤ localCut α b i :=
    hx.le.trans (Real.rpow_le_self_of_one_le (cutoff_one ha hu b i) (by norm_num))
  have hy' : |x.2| ≤ localCut α b i := by linarith only [hy,cutoff_one ha hu b i]
  have hn : ‖x‖ ≤ localCut α b i := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le hx' hy'
  linarith only [hg,hn,norm_nonneg x]

theorem cutoff_horizon (ha : 1 < α) (hu : α < 2) :
    ∀ᶠ b : ℝ in atTop, ∀ i,
      8*GlobalEnergy.testRadius α b i + 4*(T b * (6 * Q b (i+1)^4)) ≤
        localZone α b i := by
  filter_upwards [eventually_ge_atTop (40:ℝ),cutoff_wins ha hu (by norm_num : 0 < (1/4:ℝ))
    (by norm_num : (0:ℝ) < 32) 5] with b hb h
  intro i
  have h₁ : 1 ≤ GlobalEnergy.testRadius α b i := by
    change 1 ≤ √(localCut α b i)
    exact Real.one_le_sqrt.mpr (cutoff_one ha hu _ _)
  have h₂ : 1 ≤ Q b (i+1)^5 := one_le_pow₀ (one_le_Q _ _)
  have he : localZone α b i = GlobalEnergy.testRadius α b i * localCut α b i ^ (1/4:ℝ) := by
    change localCut α b i ^ (3/4:ℝ) = √(localCut α b i) * localCut α b i ^ (1/4:ℝ)
    rw [Real.sqrt_eq_rpow,← Real.rpow_add (localCut_pos _ _ _)]
    norm_num
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h i) (zero_le_one.trans h₁))
  have ht := mul_le_mul_of_nonneg_right (GlobalEnergy.time_le_Q hb (i+1))
    (by positivity : (0:ℝ) ≤ 6*Q b (i+1)^4)
  linarith only [ht,le_mul_of_one_le_left (zero_le_one.trans h₂) h₁,
    le_mul_of_one_le_right (zero_le_one.trans h₁) h₂]

theorem comparison_cost (hb : 1 ≤ b) (hk : 8*kernelMass α ≤ b)
    (hm : 1 ≤ m) (i : ℕ) {a : ℝ} (ha : |a| ≤ 4 * H b (i+1)) :
    |a| * (2 * kernelMass α * Real.exp (-19 * Q b (i+1) ^ m)) ≤ tiny b i := by
  have hq := Q_pos b (i+1)
  have hu := one_le_Q b (i+1)
  have hM := Real.self_le_rpow_of_one_le hu hm
  have h₁ : |a| ≤ 4*Q b (i+1)^3 :=
    ha.trans (mul_le_mul_of_nonneg_left (H_le_Q_cube b (i+1)) (by norm_num))
  have h₂ : |a| * (2 * kernelMass α) ≤ Q b (i+1)^4 := by
    have h := mul_le_mul_of_nonneg_left (hk.trans (Qlarge hb (i+1))) (abs_nonneg a)
    have h' := mul_le_mul_of_nonneg_right h₁ hq.le
    linarith only [h,h']
  rw [neg_mul,Real.exp_neg,← mul_assoc,tiny,← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _),← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)).trans ?_
  rw [← pow_add]
  refine (pow_le_pow_left₀ hq.le
    (by linarith [Real.add_one_le_exp (Q b (i+1))] : Q b (i+1) ≤ Real.exp (Q b (i+1))) _).trans ?_
  rw [← Real.exp_natCast_mul,Real.exp_le_exp]
  norm_num
  linarith

theorem shear_cost (hb : 1 ≤ b) (hk : k ≤ b) (i : ℕ) :
    k * H b (i+1) ≤ Q b (i+1)^4 := by
  refine (mul_le_mul_of_nonneg_right (hk.trans (Qlarge hb (i+1))) (H_pos _ _).le).trans ?_
  rw [pow_succ' _ 3]
  exact mul_le_mul_of_nonneg_left (H_le_Q_cube b (i+1)) (Q_pos _ _).le

end Geometry
end GsqgSingular.RecoveryEnergy
