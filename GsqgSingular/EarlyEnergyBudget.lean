/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyLoss
public import GsqgSingular.PacketBudgetLattice

@[expose] public section

/-!
# The scalar bootstrap margins

The same delayed exponential pays for both the terminal trace and the
young forcing. All thresholds are chosen before seeing the path.
-/

noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace GsqgSingular.EarlyEnergy
open StripTimes PacketBudget

def threshold (c l : ℝ) := exp (-(3*c/4)*nextScale l)
def traceRate (c V l : ℝ) := q l ^ V * exp (-c*nextScale l)
def sourceCost (α c V G l : ℝ) :=
  exp (G*l)*(√(8*radius α 40 l)*traceRate c V l)

theorem threshold_pos (c l : ℝ) : 0 < threshold c l := exp_pos _

theorem traceRate_pos (c V l : ℝ) : 0 < traceRate c V l :=
  mul_pos (Real.rpow_pos_of_pos (q_pos _) _) (exp_pos _)

theorem sourceCost_pos (α c V G l : ℝ) : 0 < sourceCost α c V G l :=
  mul_pos (exp_pos _) (mul_pos (Real.sqrt_pos.mpr
    (mul_pos (by norm_num) (radius_pos _ _ _))) (traceRate_pos _ _ _))

variable {α c V G T l : ℝ} {m : ℕ}

theorem trace_radius (ha : 1 < α) :
    ∀ᶠ l : ℝ in atTop, √(8*radius α 40 l) ≤ exp l := by
  filter_upwards [box_growth (show (0:ℝ) < 8 by norm_num) α,
    eventually_ge_atTop 0] with l hb hl
  have hD : 1 ≤ width α l := Real.one_le_exp (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
  have hr : radius α 40 l ≤ boxSize α l :=
    (Real.rpow_le_self_of_one_le hD (show 1-(α-1)/40 ≤ 1 by linarith)).trans
      (le_mul_of_one_le_right (width_pos α l).le
        (Real.one_le_rpow (q_ge_one l) (by norm_num : (0:ℝ)≤1000)))
  exact Real.sqrt_le_iff.mpr ⟨(exp_pos _).le,
    (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 8)).trans
      (hb.trans (le_self_pow₀ (Real.one_le_exp hl) (by decide)))⟩

theorem source_rate (ha : 1 < α) (hc : 0 < c) (V G : ℝ) (m : ℕ) :
    ∀ᶠ l : ℝ in atTop, (modes m+1) * (q l * sourceCost α c V G l) ≤ threshold c l / 4 := by
  filter_upwards [tendsto_q.eventually_ge_atTop (2*(modes m+1)), trace_radius ha,
    early_margin hc (V+1+1) (G+1)] with l hq hr h
  have hQ := q_pos l
  have hn := modes_nonneg m
  have hg := h.1
  rw [Real.rpow_add_one hQ.ne', Real.rpow_add_one hQ.ne', add_mul G,
    one_mul, exp_add] at hg
  have h₁ := mul_le_mul hq hr (Real.sqrt_nonneg _) hQ.le
  have h₂ := mul_le_mul_of_nonneg_right h₁ (by positivity :
    0 ≤ q l * exp (G*l) * (q l ^ V * exp (-c*nextScale l)))
  unfold sourceCost traceRate threshold
  linarith only [h₂,hg]

theorem trace_and_forcing (hT : T ≤ q l)
    (h : (modes m+1) * (q l * sourceCost α c V G l) ≤ threshold c l / 4) :
    modes m * (exp (G*l)^2 * (8*radius α 40 l*traceRate c V l^2)) ≤ threshold c l^2 ∧
      T * (modes m * sourceCost α c V G l) ≤ threshold c l / 4 := by
  have hQ := q_pos l
  have hn := modes_nonneg m
  have hδ := threshold_pos c l
  have hp := sourceCost_pos α c V G l
  have h₁ : (modes m+1)*sourceCost α c V G l ≤ threshold c l := by
    have h₂ := mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left hp.le (q_ge_one l)) (by positivity : 0 ≤ modes m+1)
    linarith only [h₂,h,hδ]
  constructor
  · have h₂ : modes m ≤ (modes m+1)^2 := by nlinarith
    have h₃ := (mul_le_mul_of_nonneg_right h₂ (sq_nonneg (sourceCost α c V G l)))
    rw [← mul_pow] at h₃
    refine le_trans ?_ (h₃.trans (pow_le_pow_left₀ (by positivity) h₁ 2))
    unfold sourceCost
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) (radius_pos _ _ _).le)]
  · have h₂ := mul_le_mul_of_nonneg_right hT
      (mul_nonneg hn hp.le)
    linarith only [h₂,h,mul_nonneg hQ.le hp.le]

theorem quadratic_budget {Z : ℝ} (hc : 0 < c) (hZ : 0 ≤ Z) (G : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ T : ℝ, T ≤ q l →
      T * (Z * exp (G*l)^3) * threshold c l ≤ 1/32 := by
  filter_upwards [tendsto_q.eventually_ge_atTop Z,
    precursor_cost (show 0 < 3*c/4 by positivity)
      (show (0:ℝ)<1/32 by norm_num) 2 (3*G)] with l hq h
  intro T hT
  have hQ := q_pos l
  have hδ := threshold_pos c l
  rw [Real.rpow_two, mul_assoc (3:ℝ), show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,
    Real.exp_natCast_mul] at h
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul hT hq hZ hQ.le)
    (by positivity : 0 ≤ exp (G*l)^3 * threshold c l)
  unfold threshold at *
  linarith only [h₂,h]

theorem final_margin (hc : 0 < c) (G : ℝ) :
    ∀ᶠ l : ℝ in atTop,
      4*exp (G*l)*threshold c l ≤ 1 ∧
      2*exp (G*l)*threshold c l ≤ exp (-(c/2)*nextScale l) := by
  filter_upwards [early_margin hc 0 G] with l h
  obtain ⟨_, h₁,h₂⟩ := h
  rw [Real.rpow_zero, one_mul] at h₁ h₂
  have hQ := inv_pos.mpr (q_pos l)
  unfold threshold
  constructor <;> linarith

end GsqgSingular.EarlyEnergy
