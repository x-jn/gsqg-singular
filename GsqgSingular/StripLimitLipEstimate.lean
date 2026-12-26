/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.StripLimitKernel

@[expose] public section

/-!
# A local Lipschitz bound implies the critical fractional modulus

For an operator of order β between zero and one, the integral over
radii up to ‖x‖ uses Lipschitz continuity inside the difference. From
‖x‖ to R we compare the two nearby base points. Beyond R a global
Hölder bound of exponent 1−β suffices.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real
namespace GsqgSingular.StripLimit.Inverse
open PV

variable {β L B R d : ℝ} {p : Field}

private def majorant (β L B R d : ℝ) (z : Point) : ℝ :=
  (core d).indicator (fun y => (2*L) * radius y ^ (-(1+β))) z +
  (exterior d).indicator (fun y => (2*L*d) * radius y ^ (-1-(1+β))) z +
  (exterior R).indicator (fun y => (2*B*d ^ (1-β)) * radius y ^ (-1-(1+β))) z

def lipConstant (β L B R : ℝ) : ℝ :=
  2 * L * nearMass (1+β) 1 + 2 * L * farMass (1+β) 1 + 2 * B * farMass (1+β) R

private theorem majorant_integral (hb : 0 < β) (hu : β < 1)
    (hR : 0 < R) (hd : 0 < d) (L B : ℝ) :
    Integrable (majorant β L B R d) ∧
    (∫ z, majorant β L B R d z) = lipConstant β L B R * d ^ (1-β) := by
  have hl : 1 < 1 + β := by linarith
  have hh : 1 + β < 2 := by linarith
  have hn := (integrable_indicator_iff (core_measurable d)).mpr
    ((near_integrable hh hd).const_mul (2*L))
  have hm := (integrable_indicator_iff (exterior_measurable d)).mpr
    ((far_integrable hl hd).const_mul (2*L*d))
  have hf := (integrable_indicator_iff (exterior_measurable R)).mpr
    ((far_integrable hl hR).const_mul (2*B*d ^ (1-β)))
  refine ⟨(hn.add hm).add hf, ?_⟩
  have h₁ : nearMass (1+β) d = nearMass (1+β) 1 * d ^ (1-β) := by
    rw [nearMass, nearMass, Real.one_rpow, show 2 - (1 + β) = 1 - β by ring]
    ring
  have h₂ : d * farMass (1+β) d = farMass (1+β) 1 * d ^ (1-β) := by
    rw [farMass, farMass, Real.one_rpow,
      show 1 - (1 + β) = -β by ring, show 1 - β = -β + 1 by ring, Real.rpow_add_one hd.ne']
    ring
  unfold majorant lipConstant
  have hi := integral_add (hn.add hm) hf
  simp only [Pi.add_apply] at hi
  rw [hi, integral_add hn hm, integral_indicator (core_measurable d),
    integral_indicator (exterior_measurable d), integral_indicator (exterior_measurable R),
    integral_const_mul, integral_const_mul, integral_const_mul,
    near_integral hh hd, far_integral hl hd, far_integral hl hR, h₁, mul_assoc (2 * L) d, h₂]
  ring

private def increment (p : Field) (x z : Point) : ℝ :=
  p x - (p (x + z) + p (x - z)) / 2

private theorem compare_increment (p : Field) (x z : Point) {b : ℝ}
    (h : ∀ y : Point, ‖y‖ ≤ radius z → |p (x + y) - p y| ≤ b) :
    |increment p x z - increment p 0 z| ≤ 2 * b := by
  have h₀ := h 0 (by simpa only [norm_zero] using radius_nonneg z)
  have hp := h z (norm_le_radius z)
  have hm := h (-z) ((norm_neg _).trans_le (norm_le_radius z))
  rw [add_zero] at h₀
  rw [← sub_eq_add_neg] at hm
  simp only [increment, zero_add, zero_sub, abs_le] at h₀ hp hm ⊢
  constructor <;> linarith

private theorem kernel_majorant (hb : 0 < β) (hL : 0 ≤ L)
    (hlip : ∀ x y : Point, ‖x‖ ≤ 2*R → ‖y‖ ≤ 2*R → dist (p x) (p y) ≤ L * dist x y)
    (hh : ∀ x y, dist (p x) (p y) ≤ B * dist x y ^ (1-β))
    {x : Point} (hx : ‖x‖ ≤ R) (z : Point) :
    ‖Terminal.density β p x z - Terminal.density β p 0 z‖ ≤ majorant β L B R ‖x‖ z := by
  have hR := (norm_nonneg _).trans hx
  have hr := radius_nonneg z
  have hn := Real.rpow_nonneg hr (-1 - (1+β))
  have he : ‖Terminal.density β p x z - Terminal.density β p 0 z‖ =
      radius z ^ (-1 - (1+β)) * |increment p x z - increment p 0 z| := by
    rw [Terminal.density, Terminal.density, ← mul_sub, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hr _), show -2 - β = -1 - (1 + β) by ring]
    rfl
  rw [he, majorant]
  by_cases hs : radius z ≤ ‖x‖
  · have hinc (y : Point) (hy : ‖y‖ ≤ R) : |increment p y z| ≤ L * radius z := by
      refine symmetric_bound p y z (fun w hw => ?_)
      have hw' : ‖w‖ ≤ 2 * R := by
        have h := dist_triangle w y 0
        rw [dist_zero_right, dist_zero_right, dist_comm w y] at h
        linarith
      rw [← Real.dist_eq]
      exact (hlip y w (by linarith) hw').trans (mul_le_mul_of_nonneg_left hw hL)
    have h₀ := hinc 0 (by simpa using hR)
    have h₁ := hinc x hx
    have hpow : radius z ^ (-1 - (1 + β)) * radius z = radius z ^ (-(1+β)) := by
      rcases hr.eq_or_lt with h|h
      · rw [← h, mul_zero, Real.zero_rpow (by linarith : -(1+β) ≠ 0)]
      · rw [← Real.rpow_add_one h.ne', show -1 - (1+β) + 1 = -(1+β) by ring]
    rw [indicator_of_mem (show z ∈ core ‖x‖ from hs),
      indicator_of_notMem (show z ∉ exterior ‖x‖ from not_lt.mpr hs),
      indicator_of_notMem (show z ∉ exterior R from not_lt.mpr (hs.trans hx)), add_zero, add_zero]
    refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h₁ h₀)) hn).trans_eq ?_
    rw [← hpow]
    ring
  rw [indicator_of_notMem (show z ∉ core ‖x‖ from hs), zero_add,
    indicator_of_mem (show z ∈ exterior ‖x‖ from lt_of_not_ge hs)]
  by_cases hm : radius z ≤ R
  · have hl : |increment p x z - increment p 0 z| ≤ 2 * (L * ‖x‖) := by
      refine compare_increment p x z (fun y hy => ?_)
      have hy' : ‖x + y‖ ≤ 2 * R := (norm_add_le _ _).trans (by linarith)
      have h := hlip (x + y) y hy' (by linarith)
      rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_right] at h
      exact h
    rw [indicator_of_notMem (show z ∉ exterior R from not_lt.mpr hm), add_zero]
    exact (mul_le_mul_of_nonneg_left hl hn).trans_eq (by ring)
  · have hf : |increment p x z - increment p 0 z| ≤ 2 * (B * ‖x‖ ^ (1-β)) := by
      refine compare_increment p x z (fun y _ => ?_)
      have h := hh (x + y) y
      rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_right] at h
      exact h
    rw [indicator_of_mem (show z ∈ exterior R from lt_of_not_ge hm)]
    refine (mul_le_mul_of_nonneg_left hf hn).trans ?_
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    exact le_of_eq (by ring)

/-- A Lipschitz estimate on the double ball, and a global Hölder estimate,
bound the fractional derivative at scale ‖x‖. -/
theorem lip_estimate (hb : 0 < β) (hu : β < 1) (hL : 0 ≤ L)
    (hlip : ∀ x y : Point, ‖x‖ ≤ 2*R → ‖y‖ ≤ 2*R → dist (p x) (p y) ≤ L * dist x y)
    (hh : ∀ x y, dist (p x) (p y) ≤ B * dist x y ^ (1-β))
    (hi : ∀ x, Integrable (Terminal.density β p x))
    {x : Point} (h₀ : 0 < ‖x‖) (hx : ‖x‖ ≤ R) :
    |(∫ z, Terminal.density β p x z) - ∫ z, Terminal.density β p 0 z| ≤
      lipConstant β L B R * ‖x‖ ^ (1-β) := by
  rw [← integral_sub (hi x) (hi 0), ← Real.norm_eq_abs]
  obtain ⟨hm, he⟩ := majorant_integral hb hu (h₀.trans_le hx) h₀ L B
  exact (norm_integral_le_of_norm_le hm
    (Eventually.of_forall (kernel_majorant hb hL hlip hh hx))).trans_eq he

end GsqgSingular.StripLimit.Inverse
