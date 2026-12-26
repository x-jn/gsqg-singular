/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyBudget

@[expose] public section

/-!
# Bounds for the two prepared fields

The fixed powers in the old and young estimates need not coincide.
The known source is charged an additional power of Q, uniformly over
all paths with the prescribed Cᵐ bounds.
-/

noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace GsqgSingular.EarlyEnergy
open StripTimes PacketBudget

def oldRate (α B l : ℝ) := q l ^ B * width α l ^ (-2*(α-1)/5)

theorem oldRate_pos (α B l : ℝ) : 0 < oldRate α B l :=
  mul_pos (Real.rpow_pos_of_pos (q_pos _) _) (Real.rpow_pos_of_pos (width_pos _ _) _)

variable {α c l B V D C ν : ℝ}

theorem old_decay (ha : 1 < α) (B r : ℝ) :
    ∀ᶠ l : ℝ in atTop, oldRate α B l ≤ q l ^ r := by
  have hx : -2*(α-1)/5 < 0 := by linarith
  filter_upwards [gap (zero_lt_one.trans ha) hx zero_lt_one (B-r)] with l h
  have hp := q_pos l
  rw [Real.rpow_zero, one_mul, Real.rpow_sub hp, div_mul_eq_mul_div,
    div_le_one (Real.rpow_pos_of_pos hp _)] at h
  exact h

theorem trace_decay (hc : 0 < c) (V r : ℝ) :
    ∀ᶠ l : ℝ in atTop, traceRate c V l ≤ q l ^ r := by
  filter_upwards [precursor_cost hc zero_lt_one (V-r) 0] with l h
  have hp := q_pos l
  rw [zero_mul, exp_zero, mul_one, Real.rpow_sub hp, div_mul_eq_mul_div,
    div_le_one (Real.rpow_pos_of_pos hp _)] at h
  exact h

theorem trace_succ (c V l : ℝ) :
    traceRate c (V+1) l = traceRate c V l * q l := by
  rw [traceRate,traceRate,Real.rpow_add_one (q_pos _).ne']
  ring

theorem trace_enlarge {U a : ℝ} (h₁ : c ≤ a) (h₂ : U ≤ V) (hl : 0 ≤ l) :
    traceRate a U l ≤ traceRate c V l := by
  have hz : 0 ≤ nextScale l := Real.rpow_nonneg hl _
  refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le (q_ge_one _) h₂)
    (Real.exp_le_exp.mpr ?_) (exp_pos _).le (Real.rpow_nonneg (q_pos _).le _)
  exact mul_le_mul_of_nonneg_right (neg_le_neg h₁) hz

theorem old_succ (α B l : ℝ) : oldRate α (B+1) l = oldRate α B l * q l := by
  rw [oldRate,oldRate,Real.rpow_add_one (q_pos _).ne']
  ring

theorem drift_rate (ha : 1 < α) (hc : 0 < c) (hC : 0 ≤ C) (hD : 0 ≤ D) (B V : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ ν : ℝ, ν ≤ q l ^ (-992:ℝ) →
      ν * (C * (2*D)) + oldRate α B l + traceRate c V l ≤ q l ^ (-990:ℝ) := by
  filter_upwards [old_decay ha B (-992), trace_decay hc V (-992),
    tendsto_q.eventually_ge_atTop (C * (2*D)+2)] with l ho hy hq
  intro ν hν
  have hQ := q_pos l
  have h₁ := mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ q l ^ (-992:ℝ))
  have h₂ := mul_le_mul_of_nonneg_right hν (by positivity : 0 ≤ C * (2*D))
  have h₃ : q l * q l ^ (-992:ℝ) ≤ q l ^ (-990:ℝ) := by
    rw [mul_comm,← Real.rpow_add_one hQ.ne']
    exact Real.rpow_le_rpow_of_exponent_le (q_ge_one _) (by norm_num)
  linarith only [h₁,h₂,h₃,ho,hy]

theorem force_rate (c V D : ℝ) (m : ℕ) :
    ∀ᶠ l : ℝ in atTop, 2^m*(traceRate c V l*D) + 2^m*(traceRate c V l*D) ≤
      traceRate c (V+1) l := by
  filter_upwards [tendsto_q.eventually_ge_atTop (2*2^m*D)] with l hq
  rw [trace_succ]
  linarith only [mul_le_mul_of_nonneg_left hq (traceRate_pos c V l).le]

end GsqgSingular.EarlyEnergy
