/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyKernelPV
public import Mathlib.Topology.Algebra.Group.Pointwise

@[expose] public section

/-!
# Cancellation and closed support of the early velocities

Both kernels integrate to zero on every measurable symmetric truncation
away from the origin. Adding a constant on the observation square
does not change either velocity there.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Pointwise

namespace GsqgSingular.EarlyKernel
open PV PV.Convolution EarlyProfile

variable {α d ε r c C : ℝ} {x : Point} {k f g : Field}

theorem kc_tsupport (α : ℝ) (hd : 0 < d) (hε : 0 < ε) :
    tsupport (kc α d ε) ⊆ Metric.closedBall (0:Point) d ∩ {z | ε/2 ≤ radius z} := by
  refine closure_minimal (fun z hz => ?_)
    (Metric.isClosed_closedBall.inter (isClosed_le continuous_const radius_continuous))
  rw [mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
  exact ⟨kc_support α ε hd z hz, le_of_not_gt fun h => hz (kc_zero_near α d hε h)⟩

theorem LocalKernel.symmetric_zero (hk : LocalKernel k d C) {S : Set Point}
    (hs : MeasurableSet S) (hn : ∀ z, -z ∈ S ↔ z ∈ S)
    (hr : 0 < r) (hS : S ⊆ exterior r) :
    IntegrableOn k S ∧ (∫ z in S, k z) = 0 := by
  refine ⟨(kernel_integrableOn zero_lt_one hk.bound hr).mono_set hS, ?_⟩
  rw [← integral_indicator hs]
  have he (z : Point) : S.indicator k (-z) = -S.indicator k z := by
    by_cases hz : z ∈ S
    · rw [indicator_of_mem ((hn z).mpr hz), indicator_of_mem hz, hk.bound.odd]
    · rw [indicator_of_notMem (mt (hn z).mp hz), indicator_of_notMem hz, neg_zero]
  have hp : MeasurePreserving Neg.neg (volume : Measure Point) volume := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure ℝ))
  have h := hp.integral_comp measurableEmbedding_neg (S.indicator k)
  simp_rw [he, integral_neg] at h
  exact neg_eq_self.mp h

theorem LocalKernel.truncated_constants (hk : LocalKernel k d C) (hr : 0 < r) (a : ℝ) :
    IntegrableOn (fun z => k z * a) (exterior r) ∧
      (∫ z in exterior r, k z * a) = 0 := by
  obtain ⟨hi,he⟩ := hk.symmetric_zero (exterior_measurable r)
    (fun z => by simp [exterior, radius_neg]) hr (Subset.refl _)
  exact ⟨hi.mul_const a, by rw [integral_mul_const, he, zero_mul]⟩

theorem LocalKernel.agree (hk : LocalKernel k d C)
    (h : ∀ y, ‖x-y‖ ≤ d → f y - g y = c) :
    action k f x = action k g x := by
  unfold action
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : k z = 0
  · simp [hz]
  rw [show f (x-z) - f x = g (x-z) - g x from by
    linarith [h x (by simpa using hk.pos.le),
      h (x-z) (by rw [sub_sub_cancel]; exact hk.support z hz)]]

theorem Kd_agree (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (h : ∀ y, ‖x-y‖ ≤ d → f y - g y = c) :
    Kd α d f x = Kd α d g x :=
  Prod.ext ((kd_local ha hb hd false).agree h) ((kd_local ha hb hd true).agree h)

theorem conv_agree (ha : 1 < α) (hb : α < 2) (hd : 0 < d) (hε : 0 < ε)
    (hf : Continuous f) (hg : Continuous g) (h : ∀ y, ‖x-y‖ ≤ d → f y - g y = c) :
    conv (kc α d ε) f x = conv (kc α d ε) g x := by
  have he (i : Bool) : component i (conv (kc α d ε) f x) =
      component i (conv (kc α d ε) g x) := by
    rw [congrFun (conv_eq_action α hd hε hf i) x, congrFun (conv_eq_action α hd hε hg i) x]
    exact (kc_local ha hb hd hε i).agree h
  exact Prod.ext (he false) (he true)

theorem flat (ha : 1 < α) (hb : α < 2) (hd : 0 < d) (hε : 0 < ε)
    (hf : Continuous f) (h : ∀ y, ‖x-y‖ ≤ d → f y = c) :
    Kd α d f x = 0 ∧ conv (kc α d ε) f x = 0 := by
  have hc (y : Point) (hy : ‖x-y‖ ≤ d) : f y - (0:Field) y = c := by
    simpa using h y hy
  rw [Kd_agree ha hb hd hc, conv_agree ha hb hd hε hf continuous_zero hc]
  simp [conv, Kd, squareVelocity, action]

theorem closed_support (ha : 1 < α) (hb : α < 2) (hd : 0 < d) (hε : 0 < ε)
    (hf : Continuous f) :
    tsupport (Kd α d f) ⊆ tsupport f + Metric.closedBall (0:Point) d ∧
    tsupport (conv (kc α d ε) f) ⊆ tsupport f + Metric.closedBall (0:Point) d := by
  have hc := (isClosed_tsupport f).add_right_of_isCompact (isCompact_closedBall (0:Point) d)
  have hz (x : Point) (h : x ∉ tsupport f + Metric.closedBall (0:Point) d) :
      Kd α d f x = 0 ∧ conv (kc α d ε) f x = 0 := by
    refine flat ha hb hd hε hf (c := 0) fun y hy => ?_
    by_contra h'
    apply h
    exact Set.mem_add.mpr ⟨y,subset_tsupport f h',x-y,
      by rwa [Metric.mem_closedBall, dist_zero_right],by abel⟩
  exact ⟨closure_minimal (fun x hx => Classical.byContradiction fun h => hx (hz x h).1) hc,
    closure_minimal (fun x hx => Classical.byContradiction fun h => hx (hz x h).2) hc⟩

end GsqgSingular.EarlyKernel
