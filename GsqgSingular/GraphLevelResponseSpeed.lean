/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelResponsePointwise

@[expose] public section

/-!
# Time variation of the first graph from the two weighted inputs
-/

noncomputable section
open Set MeasureTheory
namespace GsqgSingular.GraphLevel.ErrorMode.Family
open Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open Time (column shifted scaledX J)

variable {S ε : ℝ} {μ : Measure ℝ} {W : Weights (J S)}
    {m n : ℕ} {D : Family ε m}

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1000000

/-- The constant has no dependence on the period or the grid spacing. -/
def speedCost (D : Family ε m) (r : ℝ) :=
  D.toKernelData.cost * 2^m * 8 +
    Series.constant m D.toKernelData.cost 8 r * r + |lipschitzCost m D.α D.Q r|

namespace TorusResponse

variable (R : D.TorusResponse W μ) {u g : Strip W μ ε m} {r : ℝ}

theorem potential_bound (hr : 8*r < 1) (hu : ‖u‖ ≤ r) :
    ‖R.apply u‖ ≤ D.speedCost r * ‖u‖ := by
  have h₀ : 0 ≤ r := (norm_nonneg u).trans hu
  have hl := (R.plane.L.le_opNorm u).trans
    (mul_le_mul_of_nonneg_right R.plane.linear_bound (norm_nonneg u))
  have hq := (R.plane.nonlinear.quadratic hr u 0 0 (by simpa using hu)).2.1
  have hq' : ‖R.plane.p.sum u‖ ≤ Series.constant m D.toKernelData.cost 8 r * r * ‖u‖ := by
    rw [pow_two,← mul_assoc] at hq
    exact hq.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu (R.plane.nonlinear.bounds.constant_nonneg h₀)) (norm_nonneg _))
  have hc := R.correction.periodic_difference hr hu
    (show ‖(0 : Strip W μ ε m)‖ ≤ r by rwa [norm_zero])
  rw [Series.sum_zero R.correction.zero,sub_zero,sub_zero] at hc
  have hL := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [D.period.hl] : 1 ≤ D.L)
    (sub_nonpos.mpr D.ha.le)
  have hL' := Real.rpow_nonneg D.period.pos.le (1-D.α)
  have hc' : ‖R.series.sum u‖ ≤ |lipschitzCost m D.α D.Q r| * ‖u‖ := by
    refine hc.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) hL').trans
      (mul_le_of_le_one_right (abs_nonneg _) hL)
  unfold apply KernelData.Response.apply speedCost
  rw [add_mul,add_mul]
  exact (norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hl hq')) hc')

theorem speed_bound (hr : 8*r < 1) (hu : ‖u‖ ≤ r) (hn : n+1 ≤ m)
    (g : Strip W μ ε m) :
    ‖scaledX hn (R.apply u + g)‖ ≤ D.speedCost r * ‖u‖ + ‖g‖ := by
  let M := (W.diff (domain ε) (by omega : 0+n+1 ≤ m)).map μ
  have hm : ‖M‖ ≤ 1 := (W.diff (domain ε) (by omega : 0+n+1 ≤ m)).map_norm μ
  exact ((M.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hm)).trans
    ((norm_add_le _ _).trans (add_le_add (R.potential_bound hr hu) le_rfl))

/-- All three pointwise estimates needed for the first-profile comparison.
The hypotheses do not involve the derivative of the exterior scalar. -/
theorem first_controls (hS : 0 < S) (hr : 8*r < 1) (hu : ‖u‖ ≤ r)
    {hn : n+1 ≤ m} (hd : R.Driven hS.le hn u g) :
    let Z := shifted S (column hS.le u 0)
    let I := Icc (-S) 0
    (∀ t : J S, ∀ x, ∀ y ∈ bands ε, |Z ((t.val-S,x),y)| ≤ W.w t * ‖u‖) ∧
    (∀ t : J S, ∀ x, ∀ y ∈ bands ε,
      ‖fderivWithin ℝ Z (shape I (bands ε)) ((t.val-S,x),y) ((0,0),1)‖ ≤ W.w t * ‖u‖) ∧
    (∀ s, ∀ hs : s ∈ I, ∀ x, ∀ y ∈ bands ε,
      ‖fderivWithin ℝ Z (shape I (bands ε)) ((s,x),y) ((1,0),0)‖ ≤
        W.w ⟨s+S,Time.shift_mem hs⟩ * (D.speedCost r * ‖u‖ + ‖g‖)) := by
  intro Z I
  unfold Driven at hd
  refine ⟨?_,fun t x _ hy => hd.shifted_vertical hS D.small D.upper D.order t x hy,?_⟩
  · intro t x y _
    rw [← Real.norm_eq_abs]
    unfold Z
    rw [Time.shifted_point]
    exact Time.column_bound hS.le u t _ _ _
  · intro s hs x y hy
    exact (hd.shifted_temporal hS D.small D.upper D.order hs x hy).trans
      (mul_le_mul_of_nonneg_left (R.speed_bound hr hu hn g) (W.w_pos _).le)

end TorusResponse
end GsqgSingular.GraphLevel.ErrorMode.Family
