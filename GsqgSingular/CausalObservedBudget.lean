/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedWave
public import GsqgSingular.CausalObservedScales
public import GsqgSingular.PacketBudgetGeometry

@[expose] public section

/-!
# Simultaneous parameter choices for all later strips

Here i is the index of the parent. The cutoff d, comparison radius
sqrt d, and L² target are exactly those of the packet construction.
-/

noncomputable section
open Set Real Filter
namespace GsqgSingular.Causal.Observed
open Scales
variable {α b m β K : ℝ} {i : ℕ}

def cutoff (α b : ℝ) (i : ℕ) := PacketBudget.radius α 20 (L b i)
def comparison (α b : ℝ) (i : ℕ) := Real.sqrt (cutoff α b i)
def accuracy (m b : ℝ) (i : ℕ) := exp (-(Q b (i+1) ^ m))

theorem cutoff_pos (α b : ℝ) (i : ℕ) : 0 < cutoff α b i := PacketBudget.radius_pos _ _ _
theorem comparison_pos (α b : ℝ) (i : ℕ) : 0 < comparison α b i :=
  Real.sqrt_pos.mpr (cutoff_pos _ _ _)
theorem accuracy_pos (m b : ℝ) (i : ℕ) : 0 < accuracy m b i := exp_pos _

private def margin (b : ℝ) (j : ℕ) := (1/500 : ℝ) * L b j ^ (2/5 : ℝ)

theorem comparison_log (ha : 1 < α) (hu : α < 2) (b : ℝ) (i : ℕ) :
    (1/500 : ℝ) * L b (i+1) ^ (2/5:ℝ) ≤ log (comparison α b i) := by
  have hl := L_pos b i
  rw [comparison, Real.log_sqrt (cutoff_pos _ _ _).le, cutoff, PacketBudget.radius,
    log_rpow (StripTimes.width_pos _ _), StripTimes.width, log_exp, Real.sqrt_eq_rpow,
    L_succ, ← Real.rpow_mul hl.le, show (5/4:ℝ)*(2/5) = 1/2 by norm_num]
  have hp : 1/500 ≤ (1-(α-1)/20)*(α/100)/2 := by nlinarith
  exact (mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hl.le (1/2))).trans_eq (by ring)

theorem comparison_le (ha : 1 < α) (hu : α < 2) (b : ℝ) (i : ℕ) :
    comparison α b i ≤ cutoff α b i := by
  have h := comparison_log ha hu b i
  have hL := L_pos b (i+1)
  have h₁ : 1 ≤ comparison α b i :=
    (Real.one_le_exp (by positivity)).trans
      ((exp_le_exp.mpr h).trans_eq (exp_log (comparison_pos _ _ _)))
  exact (le_mul_of_one_le_right (comparison_pos _ _ _).le h₁).trans_eq
    (Real.mul_self_sqrt (cutoff_pos _ _ _).le)

private theorem accuracy_bound (hm : 1 ≤ m) (hb : 1 ≤ b) (i : ℕ) :
    accuracy m b i ≤ exp (-margin b (i+1)) := by
  have h₁ : 1 ≤ log (L b (i+1)) := hb.trans (log_L_ge_base (zero_lt_one.trans_le hb) _)
  have hL := L_pos b (i+1)
  have hQ : L b (i+1) ≤ Q b (i+1) := by
    rw [← log_le_log_iff hL (Q_pos _ _), log_Q]
    nlinarith only [h₁]
  have hpow := Real.rpow_le_self_of_one_le (one_lt_L (zero_lt_one.trans_le hb) (i+1)).le
    (by norm_num : (2:ℝ)/5 ≤ 1)
  have hQ' := Real.self_le_rpow_of_one_le (one_le_Q b (i+1)) hm
  exact exp_le_exp.mpr (neg_le_neg ((mul_le_of_le_one_left
    (Real.rpow_nonneg hL.le _) (by norm_num : (1:ℝ)/500 ≤ 1)).trans (hpow.trans (hQ.trans hQ'))))

theorem interpolation_budget (ha : 1 < α) (hu : α < 2) (hm : 1 ≤ m) (β : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ i,
      6 * (4 * Q b (i+1) ^ β) ≤ comparison α b i ∧
      accuracy m b i ≤ ((4 * Q b (i+1) ^ β)⁻¹)^3 := by
  have hcost := uniform_log_cost (p := 2/5) (q := 0) (ε := 1/500)
    (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop 1, hcost (log 6 + log 4) 0 β 0,
    hcost (3*log 4) 0 (3*β) 0] with b hb hl hr
  intro i
  have hq := Q_pos b (i+1)
  have hU : 0 < 4 * Q b (i+1)^β := by positivity
  constructor
  · rw [← log_le_log_iff (by positivity) (comparison_pos _ _ _),
      log_mul (by norm_num) hU.ne', log_mul (by norm_num) (Real.rpow_pos_of_pos hq _).ne',
      log_rpow hq,log_Q]
    exact le_trans (by linarith only [hl (i+1)]) (comparison_log ha hu b i)
  · refine (accuracy_bound hm hb i).trans ?_
    rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,log_pow,log_inv,
      log_mul (by norm_num) (Real.rpow_pos_of_pos hq _).ne',log_rpow hq,log_Q,margin]
    push_cast
    linarith only [hr (i+1)]

theorem projection_budget (ha : 1 < α) (hu : α < 2) (hm : 1 ≤ m) (hK : 0 < K) :
    ∀ᶠ b : ℝ in atTop, ∀ i,
      4 * H b (i+1) * (K * (accuracy m b i + comparison α b i ^ (-α))) ≤ tolerance b (i+1) := by
  have hcost := uniform_log_cost (p := 2/5) (q := 1/10) (ε := 1/500)
    (by norm_num) (by norm_num) (by norm_num) (log (16*K)) 0 3 1
  filter_upwards [eventually_ge_atTop 1,hcost] with b hb hc
  intro i
  let E := exp (-margin b (i+1))
  have hL := L_pos b (i+1)
  have hU := comparison_pos α b i
  have hQ := Q_pos b (i+1)
  have hH := H_pos b (i+1)
  have hE : 0 < E := exp_pos _
  have hlogE : log E = -margin b (i+1) := log_exp _
  have hU' : comparison α b i ^ (-α) ≤ E := by
    rw [Real.rpow_def_of_pos hU]
    have hl := comparison_log ha hu b i
    have hnon : 0 ≤ log (comparison α b i) := (by unfold margin; positivity : 0 ≤ margin b (i+1)).trans hl
    exact exp_le_exp.mpr (by unfold margin; nlinarith only [ha,hl,hnon])
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (H_le_Q_cube b (i+1)) (by norm_num : (0:ℝ) ≤ 4))
    (mul_le_mul_of_nonneg_left (add_le_add (accuracy_bound hm hb i) hU') hK.le)
    (by have := accuracy_pos m b i; positivity) (by positivity)).trans ?_
  rw [tolerance, FirstStretch.error, le_div_iff₀ (by norm_num : (0:ℝ) < 2),
    show 4 * Q b (i+1)^3 * (K * (E+E)) * 2 = 16*K * Q b (i+1)^3 * E by ring,
    ← log_le_log_iff (by positivity) (exp_pos _),
    log_mul (by positivity) hE.ne',log_mul (by positivity) (by positivity),
    log_pow,log_Q,hlogE,log_exp,margin]
  push_cast
  linarith only [hc (i+1)]

end GsqgSingular.Causal.Observed
