/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyKernel

@[expose] public section

/-!
# Uniform bounds through the inner cutoff

A single derivative budget for the two masks gives both the pointwise
estimate on the transition annulus and the scale-dependent masses used
by the early energy. Neither constant depends on d or ε.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Real ContDiff Topology

namespace GsqgSingular.EarlyKernel

open PV PV.Convolution

variable {α d ε R : ℝ} {z : Point} {χ : Field}

theorem ψ_deriv :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z, radius z * ‖fderiv ℝ ψ z‖ ≤ B := by
  have hc : Continuous (fun z => radius z * ‖fderiv ℝ ψ z‖) :=
    radius_continuous.mul (ψ_smooth.continuous_fderiv (by simp)).norm
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Point) (1 : ℝ)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨|B|, abs_nonneg _, fun z => ?_⟩
  by_cases hz : radius z ≤ 1
  · have hm : z ∈ Metric.closedBall (0 : Point) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_radius z).trans hz
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans ((hB z hm).trans (le_abs_self _)))
  · have he : ψ =ᶠ[𝓝 z] fun _ => 1 := by
      filter_upwards [radius_continuous.continuousAt.eventually (lt_mem_nhds (lt_of_not_ge hz))]
        with y hy
      exact ψ_one hy.le
    rw [he.fderiv_eq]
    simp

private theorem product_slope {u v : Field} {A B : ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hu' : ∀ z, |u z| ≤ 1) (hv' : ∀ z, |v z| ≤ 1)
    (hA : ∀ z, radius z * ‖fderiv ℝ u z‖ ≤ A)
    (hB : ∀ z, radius z * ‖fderiv ℝ v z‖ ≤ B) (z : Point) :
    radius z * ‖fderiv ℝ (u*v) z‖ ≤ A + B := by
  rw [fderiv_mul (hu.differentiable (by simp) z) (hv.differentiable (by simp) z)]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (radius_nonneg z)).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_add, add_comm A]
  exact add_le_add
    ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hu' z))
      (radius_nonneg z)).trans (hB z))
    ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hv' z))
      (radius_nonneg z)).trans (hA z))

theorem common_slope :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ d : ℝ, 0 < d →
      (∀ z, radius z * ‖fderiv ℝ (outer d) z‖ ≤ B) ∧
      ∀ ε : ℝ, 0 < ε → ∀ z, radius z * ‖fderiv ℝ (cut d ε) z‖ ≤ B := by
  obtain ⟨A, hA, hA'⟩ := ψ_deriv
  obtain ⟨B, hB, hB'⟩ := square_deriv
  refine ⟨2*A + 2*B, by positivity, fun d hd => ?_⟩
  have ho : ∀ z, radius z * ‖fderiv ℝ (outer d) z‖ ≤ 2*B :=
    dilation_deriv (T := dilate d) (square_smooth.of_le (by simp)) hB'
      (inv_pos.mpr hd) (radius_dilate hd)
  refine ⟨fun z => (ho z).trans (le_add_of_nonneg_left (by positivity)), fun ε hε => ?_⟩
  refine product_slope (inner_smooth ε) (outer_smooth d) ?_ (outer_le d) ?_ ho
  · exact fun z => (abs_of_nonneg (ψ_mem _).1).trans_le (ψ_mem _).2
  · exact dilation_deriv (T := dilate ε) (ψ_smooth.of_le (by simp)) hA'
      (inv_pos.mpr hε) (radius_dilate hε)

def slope : ℝ := common_slope.choose

theorem slope_nonneg : 0 ≤ slope := common_slope.choose_spec.1

theorem outer_slope (hd : 0 < d) (z : Point) :
    radius z * ‖fderiv ℝ (outer d) z‖ ≤ slope :=
  (common_slope.choose_spec.2 d hd).1 z

theorem cut_slope (hd : 0 < d) (hε : 0 < ε) (z : Point) :
    radius z * ‖fderiv ℝ (cut d ε) z‖ ≤ slope :=
  (common_slope.choose_spec.2 d hd).2 ε hε z

def powerCost (α : ℝ) : ℝ := (1 + slope) * |PV.coefficient α|

def cost (α : ℝ) : ℝ := (1 + slope) * (6 / (α * (α - 1)))

theorem cost_pos (ha : 1 < α) : 0 < cost α := by
  have hB := slope_nonneg
  have hp := sub_pos.mpr ha
  have hα := zero_lt_one.trans ha
  unfold cost
  positivity

theorem powerCost_nonneg (α : ℝ) : 0 ≤ powerCost α :=
  mul_nonneg (add_nonneg zero_le_one slope_nonneg) (abs_nonneg _)

private theorem scaled_power (ha : 1 < α) (hχ : ∀ z, |χ z| ≤ 1)
    (hD : ∀ z, radius z * ‖fderiv ℝ χ z‖ ≤ slope) (i : Bool) (z : Point) :
    |scaled α 1 χ i z| ≤ powerCost α * radius z ^ (-1-α) := by
  have hcomp (v : Point) : |component i v| ≤ ‖v‖ := by
    cases i
    · exact (Real.norm_eq_abs _).symm.le.trans (norm_fst_le v)
    · exact (Real.norm_eq_abs _).symm.le.trans (norm_snd_le v)
  rw [scaled, Real.one_rpow, one_mul, abs_mul]
  exact (mul_le_mul_of_nonneg_left ((hcomp _).trans (localized_bound ha hχ hD z))
    (abs_nonneg _)).trans_eq (by unfold powerCost; ring)

theorem kcComp_power (ha : 1 < α) (hd : 0 < d) (hε : 0 < ε) (i : Bool) (z : Point) :
    |kcComp α d ε i z| ≤ powerCost α * radius z ^ (-1-α) := by
  rw [kcComp_eq ha d hε]
  exact scaled_power ha (cut_le d ε) (cut_slope hd hε) i z

theorem kdComp_power (ha : 1 < α) (hd : 0 < d) (i : Bool) (z : Point) :
    |kdComp α d i z| ≤ powerCost α * radius z ^ (-1-α) :=
  scaled_power ha (outer_le d) (outer_slope hd) i z

theorem kc_power (ha : 1 < α) (hd : 0 < d) (hε : 0 < ε) (z : Point) :
    ‖kc α d ε z‖ ≤ powerCost α * radius z ^ (-1-α) := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (kcComp_power ha hd hε false z) (kcComp_power ha hd hε true z)

theorem kd_power (ha : 1 < α) (hd : 0 < d) (hz : z ≠ 0) :
    ‖Synthesis.rotatedGradient (outer d * green α) z‖ ≤
      powerCost α * radius z ^ (-1-α) := by
  have h (i : Bool) := kdComp_power ha hd i z
  simp_rw [kdComp_eq_gradient ha d _ hz] at h
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (h false) (h true)

private theorem common_bound (ha : 1 < α) (hb : α < 2) (hR : 0 < R)
    (hc : ContDiff ℝ ∞ χ) (he : ∀ z, χ (-z) = χ z)
    (hχ : ∀ z, |χ z| ≤ 1) (hD : ∀ z, radius z * ‖fderiv ℝ χ z‖ ≤ slope)
    (i : Bool) :
    Bound (scaled α 1 χ i) R (cost α * R ^ (1-α)) := by
  have hd : ContDiff ℝ 1 χ := hc.of_le (by simp)
  have h := of_power_bound ha hb hR (scaled_measurable hd α 1 i)
    (scaled_odd hd he α 1 i) (scaled_power ha hχ hD i)
  refine ⟨h.measurable, h.odd, h.integrable, h.mass.trans ?_⟩
  rw [powerCost, cost, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (normalized_mass ha hb hR)
    (add_nonneg zero_le_one slope_nonneg)

theorem kcComp_bound (ha : 1 < α) (hb : α < 2) (hd : 0 < d) (hε : 0 < ε)
    (i : Bool) (hR : 0 < R) :
    Bound (kcComp α d ε i) R (cost α * R ^ (1-α)) := by
  rw [kcComp_eq ha d hε]
  exact common_bound ha hb hR (cut_smooth d ε) (cut_even d ε)
    (cut_le d ε) (cut_slope hd hε) i

theorem kdComp_bound (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (i : Bool) (hR : 0 < R) :
    Bound (kdComp α d i) R (cost α * R ^ (1-α)) :=
  common_bound ha hb hR (outer_smooth d) (outer_even d) (outer_le d) (outer_slope hd) i

end GsqgSingular.EarlyKernel
