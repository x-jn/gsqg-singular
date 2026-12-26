/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstGraphSmall
public import GsqgSingular.FirstProfileWeights
public import GsqgSingular.FirstProfileTorus

@[expose] public section

/-!
# Insertion of the vertical and periodic scales
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.FirstGraph.Scale
open Horizontal Horizontal.VerticalJet Propagator WeightedStep GraphLevel GraphLevel.ErrorMode
open Horizontal.Capped (Grid)

open FirstScale FirstProfile
open PacketBudget (loss ballPower ballPower_first ballPower_ge)
open scoped Real

variable {α L f U R ε : ℝ} {φ : ℝ → ℝ}

theorem first_lower (α : ℝ) (hL : 2 ≤ L) (hf : 0 < f)
    (hh : f ≤ U) (hU : (1+U)^5 ≤ L) :
    (first α hL hf).lowerCost 5 ≤ L^(loss α 5 + 1) := by
  have hl := one_le_two.trans hL
  have hpos := zero_lt_one.trans_le hl
  have hw : 1/L^78 ≤ 1 := (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hl)).trans_eq
    one_div_one
  change (1+f)^5 * firstJetWeight (jetRatio α L) (1/L^78) 5 0 ≤ _
  rw [firstJetWeight,ratio_eq,Real.rpow_add hpos,Real.rpow_one,mul_comm _ L]
  have hh' : (1+f)^5 ≤ L :=
    (pow_le_pow_left₀ (by positivity) (add_le_add_right hh 1) 5).trans hU
  exact mul_le_mul hh' (mul_le_of_le_one_right (Real.rpow_nonneg hpos.le _) hw)
    (by positivity) hpos.le

theorem height_decay (ha : 1 < α) (hL : 0 < L) (hf : 0 < f)
    (hh : f ≤ U) (hN : 0 < waveCount α L) :
    FirstProfile.height α L f ^ (1-α) ≤ U^(α-1) / L^(3 * ballPower α 5 + 500) := by
  have hN' : 0 < (waveCount α L : ℝ) := by exact_mod_cast hN
  have hh' : 1 ≤ 2*π := by linarith only [Real.pi_gt_three]
  have hh₀ : 0 < FirstProfile.height α L f := by unfold FirstProfile.height; positivity
  rw [ballPower_first,show 1-α = -(α-1) by ring,Real.rpow_neg hh₀.le,← Real.inv_rpow hh₀.le]
  refine le_trans ?_ (reciprocal_period_q ha hL hf hh)
  apply Real.rpow_le_rpow (inv_pos.mpr hh₀).le _ (sub_pos.mpr ha).le
  rw [FirstProfile.height,inv_div]
  exact div_le_div_of_nonneg_left hf.le hN' (le_mul_of_one_le_left hN'.le hh')

def periodUnit (P : KernelData ε 5) (U : ℝ) :=
  |Family.lipschitzCost 5 P.α P.Q (1/32)| * U^(P.α-1)

theorem period_cost (s : Band.Scales (α-1) R ε) (h : Band.Bump ε φ)
    (H : Period α (FirstProfile.height α L f) (FirstProfile.width α L f))
    (hL : 1 ≤ L) (hf : 0 < f) (hh : f ≤ U) (hN : 0 < waveCount α L)
    (hC : periodUnit (plane H.ha H.hb s h) U ≤ L) :
    periodicCost (onTorus s h H) (1/32) ≤ (L^(-ballPower α 5))^2 := by
  let C := Family.lipschitzCost 5 α (plane H.ha H.hb s h).Q (1/32)
  have hc := height_decay H.ha (zero_lt_one.trans_le hL) hf hh hN
  change C * FirstProfile.height α L f^(1-α) ≤ _
  refine (mul_le_mul (le_abs_self C) hc (Real.rpow_nonneg H.pos.le _) (abs_nonneg C)).trans ?_
  rw [← mul_div_assoc]
  have he : |C| * U^(α-1) = periodUnit (plane H.ha H.hb s h) U := rfl
  rw [he,div_eq_mul_one_div]
  exact period_margin (ballPower_ge _ _) hL hC

end GsqgSingular.FirstGraph.Scale
