/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetGraph
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# The time budget

Integrate the late amplitude on its actual time interval and retain
the small variable-to-physical conversion factor in the early term.
All inequalities are uniform in the chosen frozen frequency once a
strictly positive lower bound is fixed.
-/

noncomputable section
namespace GsqgSingular.PacketBudget

open Real Filter StripTimes FirstScale MeasureTheory Set

theorem last_amplitude {L f c : ℝ} (hL : 0 < L) (hf : 0 < f) :
    L^(-78:ℝ) * exp (growth f L * (-duration c f L)) =
    L^(-78:ℝ) * exp (-c * L) := by
  have hg : 0 < growth f L := div_pos hf (pow_pos hL _)
  rw [duration, mul_neg, mul_div_cancel₀ _ hg.ne', neg_mul]

theorem late_range {l f c s : ℝ} (hl : 0 < l) (hf : 0 < f)
    (hs : s ∈ Icc (-duration c f (nextScale l)) 0) :
    start l * exp (growth f (nextScale l)*s) ∈ Icc (edge c l) (start l) := by
  have hL : 0 < nextScale l := Real.rpow_pos_of_pos hl _
  have hg : 0 < growth f (nextScale l) := div_pos hf (pow_pos hL _)
  have h₀ : 0 < start l := Real.rpow_pos_of_pos hL _
  constructor
  · unfold edge start
    rw [← last_amplitude hL hf]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.1 hg.le)) h₀.le
  · exact mul_le_of_le_one_right h₀.le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hg.le hs.2))

theorem amplitude_integral {r h : ℝ} (hr : 0 ≤ r) (hh : 0 < h) (a : ℝ) :
    (∫ s in a..(0:ℝ), r * exp (h*s)) ≤ r / h := by
  have hi : IntervalIntegrable (fun s => r * exp (h*s)) volume a 0 :=
    (by fun_prop : Continuous (fun s : ℝ => r * exp (h*s))).intervalIntegrable _ _
  have hd (s : ℝ) : HasDerivAt (fun t => r * exp (h*t) / h) (r * exp (h*s)) s := by
    have hx := ((((hasDerivAt_id' s).const_mul h).exp).const_mul r).div_const h
    exact hx.congr_deriv (by field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hi, mul_zero,
    Real.exp_zero, mul_one]
  exact sub_le_self _ (by positivity)

theorem integrated_cost {l f : ℝ} (hl : 0 < l) (hf : 0 < f) (a : ℝ) :
    (∫ s in a..(0:ℝ), start l * exp (growth f (nextScale l)*s)) ≤
      nextScale l ^ (-38:ℝ)/f := by
  have hL : 0 < nextScale l := Real.rpow_pos_of_pos hl _
  have hg : 0 < growth f (nextScale l) := div_pos hf (pow_pos hL _)
  refine (amplitude_integral (Real.rpow_pos_of_pos hL (-78:ℝ)).le hg a).trans_eq ?_
  rw [growth, div_div_eq_mul_div, ← Real.rpow_natCast, ← Real.rpow_add hL,
    show (-78:ℝ)+((40:ℕ):ℝ) = -38 by norm_num]

theorem time_budget {c G γ : ℝ} (hc : 0 < c) (hG : 0 < G) (hγ : 0 < γ) :
    ∀ᶠ l : ℝ in atTop, ∀ f : ℝ, c ≤ f → ∀ a : ℝ,
      G * (q l ^ (-1000:ℝ) + q l ^ (2:ℝ)*epsilon l^2 +
        ∫ s in a..(0:ℝ), start l * exp (growth f (nextScale l)*s))
        ≤ nextScale l ^ (-37:ℝ) ∧
      nextScale l ^ (-37:ℝ) ≤ γ/8 := by
  have hthird : (0:ℝ) < 1/3 := by norm_num
  filter_upwards [eventually_gt_atTop 0,
    neg_power_small hG hthird (by norm_num : (0:ℝ)<1000) 37, eps_small zero_lt_one 1002,
    tendsto_next.eventually (power_small (G/c) (by norm_num : (-38:ℝ) < -37) hthird),
    tendsto_next.eventually (power_small 1 (by norm_num : (-37:ℝ) < 0)
      (by positivity : (0:ℝ)<γ/8))] with l hl hQ he h₁ h₂ f hf a
  have hL : 0 < nextScale l := Real.rpow_pos_of_pos hl _
  have hq := q_pos l
  have hε := epsilon_pos l
  have hε' : epsilon l ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_pos_of_pos hL _).le)
  have h₀ : q l ^ (2:ℝ)*epsilon l^2 ≤ q l ^ (-1000:ℝ) := by
    calc
      _ = q l ^ (-1000:ℝ) * (q l ^ (1002:ℝ)*epsilon l*epsilon l) := by
        rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add hq, show (-1000:ℝ)+1002=2 by norm_num]
        ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity)
        ((mul_le_of_le_one_right (by positivity) hε').trans he)
  have hi := (integrated_cost hl (hc.trans_le hf) a).trans
    (div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hL (-38:ℝ)).le hc hf)
  rw [div_mul_eq_mul_div, mul_div_assoc] at h₁
  rw [one_mul, Real.rpow_zero, mul_one] at h₂
  exact ⟨by linarith only [hQ, h₁, mul_le_mul_of_nonneg_left h₀ hG.le,
      mul_le_mul_of_nonneg_left hi hG.le], h₂⟩

theorem first_time_budget {γ : ℝ} (hγ : 0 < γ) (G : ℝ) :
    ∀ᶠ L : ℝ in atTop, G * (L^40 * L^(-78:ℝ)) ≤ γ/8 := by
  filter_upwards [eventually_gt_atTop 0,
    power_small G (by norm_num : (-38:ℝ)<0) (by positivity : (0:ℝ)<γ/8)] with L hL h
  rw [← Real.rpow_natCast, ← Real.rpow_add hL, show ((40:ℕ):ℝ) + (-78) = -38 by norm_num]
  rwa [Real.rpow_zero, mul_one] at h

end GsqgSingular.PacketBudget
