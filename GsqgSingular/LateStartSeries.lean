/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.LateStartClip

@[expose] public section

/-!
# Initial source bounds with a single distinguished input

The slow graph is only small in the ordinary norm. To avoid charging
it the reciprocal of the initial amplitude, differentiate in the slow
direction, then put the entire time weight on the remaining increment.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Metric
open scoped ENNReal
namespace GsqgSingular.LateStart
open Horizontal Horizontal.VerticalJet Horizontal.Capped

section General
open Horizontal.Series
variable {T X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace X]
    {m : ℕ} {a b r : ℝ} {p : FormalMultilinearSeries ℂ X X}
    {O : Observations T X Y} {M : X →L[ℂ] X} {σ : T → ℂ}

theorem mixed_bound (hl : O.Local p a) (hp : Bound p m b a)
    (hm : O.Scalar M σ) (hz : p 0 = 0) (hr : a*r < 1)
    {f v : X} (hfv : ‖f‖ + ‖v‖ ≤ r) :
    ‖M (mixed p.sum f v)‖ ≤ constant m b a r * ‖M v‖ * ‖f‖ := by
  let F := fun s : ℂ => M (p.sum (s • f + v) - p.sum (s • f))
  let g := fun s : ℂ => M (p.derivSeries.sum (s • f + v) f - p.derivSeries.sum (s • f) f)
  have hs (s : ℂ) (h : s ∈ segment ℝ (0 : ℂ) 1) : ‖s • f‖ + ‖v‖ ≤ r := by
    have h₀ : segment ℝ (0 : ℂ) 1 ⊆ closedBall 0 1 :=
      (convex_closedBall _ _).segment_subset (by simp) (by simp)
    rw [norm_smul]
    exact (add_le_add (mul_le_of_le_one_left (norm_nonneg _) (by simpa using h₀ h)) le_rfl).trans hfv


  have hd (s : ℂ) (h : s ∈ segment ℝ (0 : ℂ) 1) : HasDerivAt F (g s) s := by
    have h₁ := (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (hs s h))
      hp.A_nonneg).trans_lt hr
    have h₂ := (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (norm_nonneg v)).trans
      (hs s h)) hp.A_nonneg).trans_lt hr
    have h₃ : HasDerivAt (fun z : ℂ => z • f) f s := by
      simpa only [one_smul] using (hasDerivAt_id' s).smul_const f
    have ha := (FormalMultilinearSeries.hasFDerivAt_sum (hp.in_radius h₁)).comp_hasDerivAt s
      (h₃.add_const v)
    have hb := (FormalMultilinearSeries.hasFDerivAt_sum (hp.in_radius h₂)).comp_hasDerivAt s h₃
    exact M.hasFDerivAt.comp_hasDerivAt s (ha.sub hb)
  have hb (s : ℂ) (h : s ∈ segment ℝ (0 : ℂ) 1) :
      ‖g s‖ ≤ constant m b a r * ‖M v‖ * ‖f‖ :=
    hl.weighted_derivative hp hm hr (hs s h) f
  have hb' : ‖F 1 - F 0‖ ≤ constant m b a r * ‖M v‖ * ‖f‖ := by
    simpa using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s h => (hd s h).hasDerivWithinAt) hb (convex_segment _ _)
        (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  simpa only [F, mixed, zero_smul, one_smul, zero_add, Series.sum_zero hz, sub_zero,
    map_sub, map_zero] using hb'

end General

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {m : ℕ} {a b r : ℝ} {W : Weights T} {E : Set ℝ} [CompactSpace E] {G : Grid}
    {F : Expansion G W E m b a} {K : ℝ≥0∞}


theorem expansion_mixed (h : F.Local) (σ : C(T,ℂ)) (hr : a*r < 1)
    {f v : Space G K W E m} (hfv : ‖f‖ + ‖v‖ ≤ r) :
    ‖(clock G K W E m σ).map (mixed (F.nonlinear K).sum f v)‖ ≤
      Series.constant m b a r * ‖(clock G K W E m σ).map v‖ * ‖f‖ :=
  mixed_bound (h.nonlinear K) (F.nonlinear_bounds K) (clock_scalar G K W E m σ) rfl hr hfv

theorem expansion_difference (h : F.Local) (σ : C(T,ℂ)) (hr : a*r < 1)
    {u v : Space G K W E m} (huv : ‖u‖ + ‖v‖ ≤ r) :
    ‖(clock G K W E m σ).map ((F.nonlinear K).sum u - (F.nonlinear K).sum v)‖ ≤
      Series.constant m b a r * (‖u‖ + ‖v‖) * ‖(clock G K W E m σ).map (u-v)‖ := by
  have hz : ‖(0 : Space G K W E m)‖ ≤ r := by rw [norm_zero]; exact (by positivity : 0 ≤ ‖u‖ + ‖v‖).trans huv
  have h' (y : Space G K W E m) :
      (clock G K W E m σ).map (fderiv ℂ (F.nonlinear K).sum 0 y) = 0 := by
    apply norm_eq_zero.mp
    refine le_antisymm ?_ (norm_nonneg _)
    simpa only [norm_zero, mul_zero, zero_mul] using h.tangent σ hr 0 y hz
  have hi : (observations G K W E m).Scalar (ContinuousLinearMap.id ℂ _) (fun _ => 1) :=
    fun _ _ _ => (one_smul ..).symm
  have hb := (h.nonlinear K).weighted_remainder (F.nonlinear_bounds K)
    hi (clock_scalar G K W E m σ) hr (x := 0) (u := u) (v := v) (by simpa using huv)
  simpa only [ContinuousLinearMap.id_apply, zero_add, map_sub, h', sub_zero] using hb

end GsqgSingular.LateStart
