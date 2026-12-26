/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowLate

@[expose] public section

/-!
# Propagation before the wave

A vertical budget holds simultaneously at all future endpoints. This
avoids multiplying the bound on the ratio of the lengths at every jump.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real MeasureTheory Filter Stretch MovingFrame

variable {a b t u v B E I R : ℝ} {g d : ℝ → ℝ} {x y : Point} {w : ℝ → Point}

/-- The reference interval is [a,b], and t is the time of the current observation. -/
structure Envelope (g : ℝ → ℝ) (a b B t I : ℝ) (x : Point) : Prop where
  first : |x.1| ≤ (1 + 4*B*(t-a))*I
  second : ∀ s ∈ Icc t b, |g t ^ 2 * x.2| ≤ 4*g s^2*I

theorem Envelope.start (hg : ∀ s ∈ Icc a b, g a ^ 2 ≤ 4*g s ^ 2)
    (hx : ‖x‖ ≤ I) (B : ℝ) : Envelope g a b B a I x := by
  constructor
  · simpa using (norm_fst_le x).trans hx
  · intro s hs
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul (hg s hs) ((norm_snd_le x).trans hx) (abs_nonneg _) (by positivity)

theorem Envelope.jump (h : Envelope g a b B t I x) (hb : 0 ≤ B) (ht : a ≤ t)
    (hg : ∀ s ∈ Icc t b, g t ^ 2 ≤ 4*g s ^ 2)
    (hy : ‖y-x‖ ≤ E) : Envelope g a b B t (I+E) y := by
  have he : 0 ≤ E := (norm_nonneg _).trans hy
  constructor
  · have hf : |y.1-x.1| ≤ E := (norm_fst_le (y-x)).trans hy
    linarith only [h.first,hf,abs_sub_abs_le_abs_sub y.1 x.1,
      mul_nonneg (mul_nonneg hb (sub_nonneg.mpr ht)) he]
  · intro s hs
    have hv : |y.2-x.2| ≤ E := (norm_snd_le (y-x)).trans hy
    have hd : |g t ^ 2*(y.2-x.2)| ≤ 4*g s ^ 2*E := by
      rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul (hg s hs) hv (abs_nonneg _) (by positivity)
    rw [mul_sub] at hd
    linarith only [h.second s hs,hd,abs_sub_abs_le_abs_sub (g t^2*y.2) (g t^2*x.2)]

theorem Envelope.vertical (h : Envelope g a b B t I x) (ht : t ≤ b) (hg : 0 < g t) :
    |x.2| ≤ 4*I := by
  have hh := h.second t (left_mem_Icc.mpr ht)
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)] at hh
  exact (mul_le_mul_iff_right₀ (pow_pos hg 2)).mp (by linarith only [hh])

theorem Envelope.bound (h : Envelope g a b B t I x) (ht : t ∈ Icc a b)
    (hg : 0 < g t) (hb : 0 ≤ B) (hi : 0 ≤ I) :
    ‖x‖ ≤ (4 + 4*B*(b-a))*I := by
  refine max_le ?_ ?_
  · change |x.1| ≤ _
    linarith only [h.first,hi,mul_nonneg (mul_nonneg hb (sub_nonneg.mpr ht.2)) hi]
  · change |x.2| ≤ _
    linarith only [h.vertical ht.2 hg,
      mul_nonneg (mul_nonneg hb (sub_nonneg.mpr (ht.1.trans ht.2))) hi]

structure Arc (g d : ℝ → ℝ) (B u v : ℝ) (w : ℝ → Point) : Prop where
  xac : AbsolutelyContinuousOnInterval (fun r => (w r).1) u v
  yac : AbsolutelyContinuousOnInterval (fun r => (g r)^2 * (w r).2) u v
  cost : IntervalIntegrable d volume u v
  nonneg : ∀ᵐ r, r ∈ Icc u v → 0 ≤ d r
  first : ∀ᵐ r, r ∈ Icc u v → |deriv (fun t => (w t).1) r| ≤ B*|(w r).2| + d r
  second : ∀ᵐ r, r ∈ Icc u v →
    |deriv (fun t => (g t)^2 * (w t).2) r| ≤ (g r)^2 * d r

namespace Arc

variable (h : Arc g d B u v w)
include h

theorem nonneg_integral (huv : u ≤ v) : 0 ≤ ∫ r in u..v, d r := by
  have hc : IntervalIntegrable (fun _ => (0:ℝ)) volume u v := intervalIntegrable_const
  have he := intervalIntegral.integral_mono_ae_restrict huv hc h.cost
    ((ae_restrict_iff' measurableSet_Icc).mpr h.nonneg)
  simpa using he

theorem monotone_integral (ht : t ∈ Icc u v) :
    (∫ r in u..t, d r) ≤ ∫ r in u..v, d r := by
  have hu := h.cost.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ht))
  have hv := h.cost.mono_set (uIcc_subset_uIcc_right (Icc_subset_uIcc ht))
  rw [← intervalIntegral.integral_add_adjacent_intervals hu hv]
  apply le_add_of_nonneg_right
  have hc : IntervalIntegrable (fun _ => (0:ℝ)) volume t v := intervalIntegrable_const
  have he := intervalIntegral.integral_mono_ae_restrict ht.2 hc hv
    ((ae_restrict_iff' measurableSet_Icc).mpr
      (h.nonneg.mono fun _ h' hr => h' (Icc_subset_Icc_left ht.1 hr)))
  simpa using he

theorem vertical (hu : u ∈ Icc a b)
    (hg : ∀ r s, a ≤ r → r ≤ s → s ≤ b → g r ^ 2 ≤ 4*g s^2)
    (hi : Envelope g a b B u I (w u)) (ht : t ∈ Icc u v)
    (s : ℝ) (hs : s ∈ Icc t b) :
    |g t^2*(w t).2| ≤ 4*g s^2*(I + ∫ r in u..v, d r) := by
  have hu' := uIcc_subset_uIcc_left (Icc_subset_uIcc ht)
  have hd := (h.cost.mono_set hu').const_mul (4*g s^2)
  have hp := ac_increment ht.1 (h.yac.mono hu') hd (by
    filter_upwards [h.second,h.nonneg] with r h' hr' hr
    have hr'' := Icc_subset_Icc_right ht.2 hr
    exact (h' hr'').trans (mul_le_mul_of_nonneg_right
      (hg _ _ (hu.1.trans hr.1) (hr.2.trans hs.1) hs.2) (hr' hr'')))
  rw [intervalIntegral.integral_const_mul] at hp
  have hle := mul_le_mul_of_nonneg_left (h.monotone_integral ht)
    (show 0 ≤ 4*g s^2 by positivity)
  linarith only [hp,hle,hi.second s ⟨ht.1.trans hs.1,hs.2⟩,
    abs_sub_abs_le_abs_sub (g t^2*(w t).2) (g u^2*(w u).2)]

theorem propagate (hu : u ∈ Icc a b) (hv : v ∈ Icc u b) (hb : 0 ≤ B)
    (hp : ∀ r ∈ Icc a b, 0 < g r)
    (hg : ∀ r s, a ≤ r → r ≤ s → s ≤ b → g r ^ 2 ≤ 4*g s^2)
    (hi : Envelope g a b B u I (w u)) :
    Envelope g a b B v (I + ∫ r in u..v, d r) (w v) := by
  have hj := h.nonneg_integral hv.1
  let J := I + ∫ r in u..v, d r
  have hy (r : ℝ) (hr : r ∈ Icc u v) : |(w r).2| ≤ 4*J := by
    have he := h.vertical hu hg hi hr r (left_mem_Icc.mpr (hr.2.trans hv.2))
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)] at he
    exact (mul_le_mul_iff_right₀ (pow_pos (hp r (Icc_subset_Icc hu.1 hv.2 hr)) 2)).mp
      (by unfold J; linarith only [he])
  refine ⟨?_,h.vertical hu hg hi (right_mem_Icc.mpr hv.1)⟩
  have hc : IntervalIntegrable (fun _ => B*(4*J)) volume u v := intervalIntegrable_const
  have he := ac_increment hv.1 h.xac (hc.add h.cost) (by
    filter_upwards [h.first] with r h' hr
    exact (h' hr).trans (add_le_add (mul_le_mul_of_nonneg_left (hy r hr) hb) le_rfl))
  rw [intervalIntegral.integral_add hc h.cost,intervalIntegral.integral_const,
    smul_eq_mul] at he
  unfold J at he
  linarith only [he,hi.first,abs_sub_abs_le_abs_sub (w v).1 (w u).1,
    mul_nonneg (mul_nonneg hb (sub_nonneg.mpr hu.1)) hj]

end Arc
end GsqgSingular.OldFlow
end
