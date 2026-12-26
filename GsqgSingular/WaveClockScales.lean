/- Jianuo Xu, 2026. CC BY 4.0. Extends the comparisons of
   x-jn/gsqg-blowup, Gsqg/StripTimes.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. -/
module

public import GsqgSingular.StripTimes
public import Mathlib.Analysis.Asymptotics.Arith

@[expose] public section

/-!
# Scale separations for a strip

The small powers in the two far-field terms can be chosen independently.
In particular the tails can use the order α − 1 even as it tends to zero.
The limit is in l at fixed exponents.
-/

noncomputable section
namespace GsqgSingular.StripTimes

open Real Filter Asymptotics

def width (α l : ℝ) := exp (α / 100 * √l)
def cutoff (α M l : ℝ) := width α l / (100 * q l ^ M)

theorem width_pos (α l : ℝ) : 0 < width α l := exp_pos _

theorem cutoff_pos (α M l : ℝ) : 0 < cutoff α M l :=
  div_pos (width_pos _ _) (mul_pos (by norm_num) (Real.rpow_pos_of_pos (q_pos l) M))

theorem epsilon_pos (l : ℝ) : 0 < epsilon l := exp_pos _

theorem polynomial_little_o (a : ℝ) {b : ℝ} (hb : 0 < b) :
    (fun l => nextScale l ^ a) =o[atTop] (fun l => q l ^ b) := by
  refine isLittleO_iff.mpr fun c hc => ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), power_absorbed c⁻¹ (5 / 4 * a) hb]
    with l hl h
  have hq := q_pos l
  rw [inv_mul_le_iff₀ hc, Real.rpow_mul hl.le] at h
  rw [Real.norm_of_nonneg (by unfold nextScale; positivity), Real.norm_of_nonneg (by positivity)]
  exact h

private theorem little_o_of_log {f g : ℝ → ℝ}
    (hf : ∀ l > 0, 0 < f l) (hg : ∀ l > 0, 0 < g l)
    (h : ∀ C : ℝ, ∀ᶠ l : ℝ in atTop, C + log (f l) ≤ log (g l)) :
    f =o[atTop] g := by
  refine isLittleO_iff.mpr fun c hc => ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), h (-log c)] with l hl hlog
  rw [Real.norm_of_nonneg (hf _ hl).le, Real.norm_of_nonneg (hg _ hl).le,
    ← Real.log_le_log_iff (hf _ hl) (mul_pos hc (hg _ hl)), Real.log_mul hc.ne' (hg _ hl).ne']
  linarith

theorem epsilon_little_o (a : ℝ) {b : ℝ} (hb : 0 < b) :
    (fun l => q l ^ a * epsilon l ^ b) =o[atTop] (fun _ => (1 : ℝ)) := by
  refine little_o_of_log (fun l _ => mul_pos (Real.rpow_pos_of_pos (q_pos l) _)
    (Real.rpow_pos_of_pos (epsilon_pos l) _)) (fun _ _ => one_pos) fun C => ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    log_losses C a 0 (by norm_num : (0:ℝ) < 1/12) (by norm_num : (0:ℝ) < 1/12) hb]
    with l hl h
  rw [Real.log_mul (Real.rpow_pos_of_pos (q_pos l) _).ne'
    (Real.rpow_pos_of_pos (epsilon_pos l) _).ne', Real.log_rpow (q_pos l),
    Real.log_rpow (epsilon_pos l), epsilon_eq hl, Real.log_exp, Real.log_one]
  linarith

theorem width_little_o {α β : ℝ} (ha : 0 < α) (hβ : 0 < β) (a b : ℝ) :
    (fun l => q l ^ a * width α l ^ (-β)) =o[atTop] (fun l => epsilon l ^ b) := by
  refine little_o_of_log (fun l _ => mul_pos (Real.rpow_pos_of_pos (q_pos l) _)
    (Real.rpow_pos_of_pos (width_pos α l) _))
    (fun l _ => Real.rpow_pos_of_pos (epsilon_pos l) _) fun C => ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), log_losses C a b
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1:ℝ)/12 < 1/2)
    (by positivity : 0 < β * α / 100)] with l hl h
  rw [Real.log_mul (Real.rpow_pos_of_pos (q_pos l) _).ne'
    (Real.rpow_pos_of_pos (width_pos α l) _).ne', Real.log_rpow (q_pos l),
    Real.log_rpow (width_pos α l), width, Real.log_exp, Real.sqrt_eq_rpow,
    Real.log_rpow (epsilon_pos l), epsilon_eq hl, Real.log_exp]
  linarith

theorem cutoff_little_o {α β : ℝ} (ha : 0 < α) (hβ : 0 < β) (M a b : ℝ) :
    (fun l => q l ^ a * cutoff α M l ^ (-β)) =o[atTop] (fun l => epsilon l ^ b) := by
  refine little_o_of_log (fun l _ => mul_pos (Real.rpow_pos_of_pos (q_pos l) _)
    (Real.rpow_pos_of_pos (cutoff_pos α M l) _))
    (fun l _ => Real.rpow_pos_of_pos (epsilon_pos l) _) fun C => ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), log_losses (C + β * log 100) (a + β * M) b
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1:ℝ)/12 < 1/2)
    (by positivity : 0 < β * α / 100)] with l hl h
  have hq := q_pos l
  rw [Real.log_mul (Real.rpow_pos_of_pos hq _).ne'
    (Real.rpow_pos_of_pos (cutoff_pos α M l) _).ne', Real.log_rpow hq,
    Real.log_rpow (cutoff_pos α M l), cutoff, Real.log_div (width_pos α l).ne'
      (by positivity : 100 * q l ^ M ≠ 0), Real.log_mul (by norm_num)
      (Real.rpow_pos_of_pos hq _).ne', Real.log_rpow hq, width, Real.log_exp,
    Real.sqrt_eq_rpow, Real.log_rpow (epsilon_pos l), epsilon_eq hl, Real.log_exp]
  linarith

theorem shear_little_o (a b : ℝ) :
    (fun l => q l ^ a * exp (-(l ^ (1/10 : ℝ)))) =o[atTop] (fun l => epsilon l ^ b) := by
  refine little_o_of_log (fun l _ => mul_pos (Real.rpow_pos_of_pos (q_pos l) _) (exp_pos _))
    (fun l _ => Real.rpow_pos_of_pos (epsilon_pos l) _) fun C => ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    log_losses C a b (by norm_num : (0:ℝ) < 1/10) (by norm_num : (1:ℝ)/12 < 1/10)
      (by norm_num : (0:ℝ) < 1)] with l hl h
  rw [Real.log_mul (Real.rpow_pos_of_pos (q_pos l) _).ne' (exp_pos _).ne',
    Real.log_rpow (q_pos l), Real.log_exp, Real.log_rpow (epsilon_pos l), epsilon_eq hl,
    Real.log_exp]
  linarith

/-- The two small spatial powers need not agree with each other or with
the exponent of ε. -/
theorem far_little_o {α β γ : ℝ} (ha : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (M a b : ℝ) :
    (fun l => q l ^ a * (width α l ^ (-β) + cutoff α M l ^ (-γ) + exp (-(l ^ (1/10 : ℝ)))))
      =o[atTop] (fun l => epsilon l ^ b) := by
  simpa only [mul_add] using
    ((width_little_o ha hβ a b).add (cutoff_little_o ha hγ M a b)).add (shear_little_o a b)

theorem exponential_little_o (a c : ℝ) {b : ℝ} (hb : 0 < b) :
    (fun l => q l ^ a * exp (c * l)) =o[atTop] (fun l => exp (b * nextScale l)) := by
  refine little_o_of_log (fun l _ => mul_pos (Real.rpow_pos_of_pos (q_pos l) _) (exp_pos _))
    (fun _ _ => exp_pos _) fun C => ?_
  filter_upwards [log_losses C a c (by norm_num : (0:ℝ) < 5/4)
    (by norm_num : (1:ℝ) < 5/4) hb] with l h
  rw [Real.log_mul (Real.rpow_pos_of_pos (q_pos l) _).ne' (exp_pos _).ne',
    Real.log_rpow (q_pos l), Real.log_exp, Real.log_exp, nextScale]
  rw [Real.rpow_one] at h
  linarith

end GsqgSingular.StripTimes
