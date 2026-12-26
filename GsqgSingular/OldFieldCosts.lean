/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldRows

@[expose] public section

/-!
# Uniform losses in the comparison on a whole trial row

The exponent of the observation radius is fixed but arbitrary.
A common reserve pays for the size of the field, one Taylor factor
in the old rows and a further factor of the radius for the velocity.
-/

noncomputable section
open Real Set Filter
namespace GsqgSingular.OldField
open Scales
open Causal.Observed (accuracy cutoff comparison comparison_log comparison_pos cutoff_pos)

variable {α a b q R m : ℝ} {p : ℕ}

def reserve (q R : ℝ) := (q⁻¹)^510 / (q*q^5*R^2)

theorem reserve_pos (hq : 0 < q) (hR : 0 < R) : 0 < reserve q R := by
  unfold reserve
  positivity

theorem log_reserve (hq : 0 < q) (p : ℕ) :
    log (reserve q (q^p)) = -(516+2*(p:ℝ)) * log q := by
  rw [reserve,log_div (by positivity) (by positivity),log_pow,log_inv,
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow]
  push_cast
  ring

theorem height_le (b : ℝ) (i : ℕ) : H b (i+1) ≤ Q b i ^ 5 := by
  refine (H_le_Q_cube b (i+1)).trans ?_
  rw [← log_le_log_iff (pow_pos (Q_pos _ _) _) (pow_pos (Q_pos _ _) _),
    log_pow,log_pow,log_Q,log_Q,log_L_succ]
  push_cast
  linarith only [sq_nonneg (log (L b i))]

private theorem cutoff_cost (ha : 1 < α) (hu : α < 2) (hb : 0 < b) (i : ℕ) :
    cutoff α b (i+1) ^ (-α) ≤ comparison α b i ^ (1-α) := by
  have h := comparison_log ha hu b (i+1)
  have hL := L_pos b (i+2)
  have hn : 0 ≤ log (comparison α b (i+1)) :=
    (show 0 ≤ (1/500:ℝ) * L b (i+2)^(2/5:ℝ) by positivity).trans h
  have hd : 1 ≤ cutoff α b (i+1) :=
    ((Real.log_nonneg_iff (comparison_pos _ _ _)).mp hn).trans
      (Causal.Observed.comparison_le ha hu _ _)
  have hc : comparison α b i ≤ cutoff α b (i+1) := by
    refine (Causal.Observed.comparison_le ha hu _ _).trans ?_
    unfold cutoff PacketBudget.radius
    refine Real.rpow_le_rpow (StripTimes.width_pos _ _).le ?_ (by linarith)
    rw [StripTimes.width,StripTimes.width,Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt ((L_strictMono hb).monotone (Nat.le_succ _))) (by linarith)
  exact (Real.rpow_le_rpow_of_exponent_le hd (show -α ≤ 1-α by linarith)).trans
    (Real.rpow_le_rpow_of_nonpos (comparison_pos _ _ _) hc (by linarith))

structure RowCosts (α m b : ℝ) (p i : ℕ) : Prop where
  old : FirstStretch.error (L b i) ≤ reserve (Q b (i+1)) (Q b (i+1)^p)
  separated : exp (-(9/10)*L b i ^ (9/10:ℝ)) ≤ reserve (Q b (i+1)) (Q b (i+1)^p)
  child : cutoff α b (i+1) ^ (-α) ≤ reserve (Q b (i+1)) (Q b (i+1)^p)
  compare : accuracy m b i ≤ reserve (Q b (i+1)) (Q b (i+1)^p)
  tail : comparison α b i ^ (1-α) ≤ reserve (Q b (i+1)) (Q b (i+1)^p)
  room : 2*Q b (i+1)^p ≤ comparison α b i

theorem eventually_costs (ha : 1 < α) (hu : α < 2) (hm : 1 ≤ m) (p : ℕ) :
    ∀ᶠ b : ℝ in atTop, ∀ i, RowCosts α m b p i := by
  let N := 516+2*(p:ℝ)
  have ho := uniform_log_cost (p := 1/10) (q := 0) (ε := 1)
    (by norm_num) (by norm_num) zero_lt_one 0 0 (N*(25/16)) 0
  have hs := uniform_log_cost (p := 9/10) (q := 0) (ε := 9/10)
    (by norm_num) (by norm_num) (by norm_num) 0 0 (N*(25/16)) 0
  have ht := uniform_log_cost (p := 2/5) (q := 0) (ε := (α-1)/500)
    (by norm_num) (by norm_num) (by linarith) 0 0 N 0
  have hr := Causal.Observed.interpolation_budget ha hu hm (p:ℝ)
  filter_upwards [eventually_ge_atTop 1,ho,hs,ht,hr] with b hb h₁ h₂ h₃ h₄
  intro i
  have hb' := zero_lt_one.trans_le hb
  let q := Q b (i+1)
  let Z := reserve q (q^p)
  have hq : 0 < q := Q_pos _ _
  have hZ : 0 < Z := reserve_pos hq (by positivity)
  have hlog : log Z = -N * (log (L b (i+1)))^2 := by
    unfold Z q
    rw [log_reserve (Q_pos _ _) p,log_Q]
  have hlog' : log Z = -N * ((5/4)*log (L b i))^2 := by rw [hlog,log_L_succ]
  have htail : comparison α b i ^ (1-α) ≤ Z := by
    rw [← log_le_log_iff (Real.rpow_pos_of_pos (comparison_pos _ _ _) _) hZ,
      log_rpow (comparison_pos _ _ _),hlog]
    linarith only [h₃ (i+1),
      mul_le_mul_of_nonneg_left (comparison_log ha hu b i) (sub_pos.mpr ha).le]
  have hold : FirstStretch.error (L b i) ≤ Z := by
    rw [FirstStretch.error,← log_le_log_iff (exp_pos _) hZ,log_exp,hlog']
    linarith only [h₁ i]
  refine ⟨hold,?_,(cutoff_cost ha hu hb' i).trans htail,?_,htail,?_⟩
  · change _ ≤ Z
    rw [← log_le_log_iff (exp_pos _) hZ,log_exp,hlog']
    linarith only [h₂ i]
  · refine le_trans ?_ hold
    rw [accuracy,FirstStretch.error,exp_le_exp,neg_le_neg_iff]
    have hL : L b (i+1) ≤ q := by
      rw [← log_le_log_iff (L_pos _ _) hq,show log q = _ from log_Q b (i+1)]
      nlinarith only [hb.trans (log_L_ge_base hb' (i+1))]
    exact (Real.rpow_le_self_of_one_le (one_lt_L hb' _).le (by norm_num : (1:ℝ)/10 ≤ 1)).trans
      (((L_strictMono hb').monotone (Nat.le_succ i)).trans
        (hL.trans (Real.self_le_rpow_of_one_le (one_le_Q _ _) hm)))
  · have h := (h₄ i).1
    rw [Real.rpow_natCast] at h
    linarith only [h,pow_pos (Q_pos b (i+1)) p]

end GsqgSingular.OldField
end
