/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowBox
public import GsqgSingular.OldFlowClock

@[expose] public section

/-!
# Late displacement on an arbitrary physical prefix

The vertical displacement uses the actual integral of the growing wave.
Estimating it by its final amplitude times the length of the clock interval
would lose the strict margin for the vertical exit.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real MeasureTheory Stretch
set_option maxRecDepth 4096

def horizontal (K t : ℝ) (ν : ℝ → ℝ) (r : ℝ) := K * t^37 * ν r
def vertical (K t f : ℝ) (s ν : ℝ → ℝ) (r : ℝ) := K * (wave t f (s r) + t^400) * ν r

variable {a b t f K C D L r : ℝ} {s ν : ℝ → ℝ}

namespace LateClock
variable (h : LateClock a b t f K s ν)
include h

theorem wave_upper (hr : r ∈ Icc a b) : 0 ≤ wave t f (s r) ∧ wave t f (s r) ≤ t^78 := by
  have ht := h.pos
  have hf := h.rate
  unfold wave
  exact ⟨by positivity,mul_le_of_le_one_right (by positivity)
    (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) (h.range _ hr).2))⟩

theorem wave_derivative (hr : r ∈ Icc a b) :
    HasDerivWithinAt (fun u => wave t f (s u))
      (f*t^40 * wave t f (s r) * ν r) (Icc a b) r := by
  unfold wave
  apply (((h.deriv _ hr).const_mul (f*t^40)).exp.const_mul (t^78)).congr_deriv
  ring

theorem horizontal_budget : Budget (horizontal K t ν) a b := by
  have ht := h.pos
  have hk := zero_lt_one.trans_le h.large
  refine ⟨((continuousOn_const (c := K*t^37)).mul h.cont).intervalIntegrable_of_Icc h.time,?_⟩
  intro r hr
  exact mul_nonneg (by positivity) (h.speed _ hr)

theorem vertical_budget : Budget (vertical K t f s ν) a b := by
  have ht := h.pos
  have hk := zero_lt_one.trans_le h.large
  have hw : ContinuousOn (fun r => wave t f (s r)) (Icc a b) :=
    fun _ hr => (h.wave_derivative hr).continuousWithinAt
  have he : ContinuousOn (fun r => wave t f (s r) + t^400) (Icc a b) :=
    hw.add continuousOn_const
  have hc : ContinuousOn (fun r => K * (wave t f (s r) + t^400)) (Icc a b) :=
    continuousOn_const.mul he
  refine ⟨(hc.mul h.cont).intervalIntegrable_of_Icc h.time,?_⟩
  intro r hr
  exact mul_nonneg (mul_nonneg hk.le (add_nonneg (h.wave_upper hr).1 (by positivity)))
    (h.speed _ hr)

theorem duration : s b - s a ≤ K/t^41 := by
  linarith only [(h.range _ (left_mem_Icc.mpr h.time)).1,
    (h.range _ (right_mem_Icc.mpr h.time)).2]

theorem horizontal_cost : (∫ r in a..b, horizontal K t ν r) ≤ K^2 / t^4 := by
  have hd (r : ℝ) (hr : r ∈ Icc a b) :
      HasDerivWithinAt (fun u => K * t^37 * s u) (horizontal K t ν r) (Icc a b) r :=
    (h.deriv r hr).const_mul _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.time
    (fun _ hr => (hd _ hr).continuousWithinAt)
    (fun _ hr => (hd _ (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2))
    h.horizontal_budget.integrable,← mul_sub]
  have ht := h.pos
  have hk := zero_lt_one.trans_le h.large
  exact (mul_le_mul_of_nonneg_left h.duration (show 0 ≤ K*t^37 by positivity)).trans_eq
    (by field_simp)

theorem vertical_cost : (∫ r in a..b, vertical K t f s ν r) ≤ 2*K^2*t^38 := by
  have ht := h.pos
  have hf := h.rate
  have hk := zero_lt_one.trans_le h.large
  let H u := K * ((1/(f*t^40)) * wave t f (s u) + t^400 * s u)
  have hd (r : ℝ) (hr : r ∈ Icc a b) :
      HasDerivWithinAt H (vertical K t f s ν r) (Icc a b) r := by
    apply ((((h.wave_derivative hr).const_mul (1/(f*t^40))).add
      ((h.deriv _ hr).const_mul (t^400))).const_mul K).congr_deriv
    rw [vertical]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.time
    (fun _ hr => (hd _ hr).continuousWithinAt)
    (fun _ hr => (hd _ (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2))
    h.vertical_budget.integrable]
  have h₁ : 1/(f*t^40) * (wave t f (s b) - wave t f (s a)) ≤ K*t^38 := by
    calc
      _ ≤ 1/(f*t^40)*t^78 := mul_le_mul_of_nonneg_left
        ((sub_le_self _ (h.wave_upper (left_mem_Icc.mpr h.time)).1).trans
          (h.wave_upper (right_mem_Icc.mpr h.time)).2) (by positivity)
      _ = 1/f*t^38 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hf).mpr h.lower) (by positivity)
  have h₂ : t^400 * (s b - s a) ≤ K*t^38 := by
    calc
      _ ≤ t^400 * (K/t^41) := mul_le_mul_of_nonneg_left h.duration (by positivity)
      _ = K*t^359 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one ht.le h.small (by decide)) hk.le
  unfold H
  linarith only [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hk.le]

theorem late_margins (hsmall : (1+2*K^2)*t < 1) (hc : L + D*C ≤ t^38) :
    L + (∫ r in a..b, horizontal K t ν r) + D*C < (t⁻¹)^6 ∧
    L + (∫ r in a..b, vertical K t f s ν r) + D*C < t^37 := by
  have ht := h.pos
  have ht' := h.small
  constructor
  · have h₁ : t^38 ≤ 1/t^4 := (pow_le_one₀ ht.le ht').trans
      ((one_le_div (by positivity)).mpr (pow_le_one₀ ht.le ht'))
    have h₂ : (1+K^2)*t^2 < 1 :=
      lt_of_le_of_lt (mul_le_mul (by nlinarith only [sq_nonneg K] : 1+K^2 ≤ 1+2*K^2)
        (pow_le_of_le_one ht.le ht' (by decide)) (by positivity) (by positivity)) hsmall
    calc
      _ ≤ (1+K^2)/t^4 := by rw [add_div]; linarith only [hc,h₁,h.horizontal_cost]
      _ < (t⁻¹)^6 := by field_simp; exact h₂
  · have h₁ : (1+2*K^2)*t^38 < t^37 := by
      rw [pow_succ t 37]
      linarith only
        [mul_lt_mul_of_pos_left hsmall (pow_pos ht 37)]
    linarith only [h₁,hc,h.vertical_cost]

end LateClock
end GsqgSingular.OldFlow
end
