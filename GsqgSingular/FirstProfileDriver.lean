/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelResponseFirst

@[expose] public section

/-!
# Time derivative of the first-strip graph

The derivative lowers the total order by one. The coefficient bound
depends on the fixed plane kernel data, uniformly in the actual period,
the frequency measure and the clock length.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set MeasureTheory GraphLevel GraphLevel.ErrorMode
open Horizontal Horizontal.Weights Horizontal.VerticalJet
open Horizontal.KernelData (Strip)

variable {T e : ℝ} {m n : ℕ} {μ : Measure ℝ} {W : Weights (Time.J T)}
  {D : Family e m}

def driverPrice (K : KernelData e m) :=
  (K.cost * 2^m * 8 + |Series.majorant (m+1) (K.cost * 2^m * 8) 8 (1/32)|) +
    |Family.lipschitzCost m K.α K.Q (1/32)|

theorem driverPrice_nn (K : KernelData e m) : 0 ≤ driverPrice K := by
  have hc := K.cost_nonneg
  unfold driverPrice
  positivity

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 900000

theorem potential_bound (R : D.TorusResponse W μ)
    (u : Strip W μ e m) (hu : ‖u‖ ≤ 1/32) :
    ‖R.apply u‖ ≤ driverPrice D.toKernelData * ‖u‖ := by
  have h₀ : ‖(0 : Strip W μ e m)‖ ≤ 1/32 := by norm_num
  have hr : (8:ℝ)*(1/32) < 1 := by norm_num
  have hl := (R.plane.L.le_opNorm u).trans
    (mul_le_mul_of_nonneg_right R.plane.linear_bound (norm_nonneg _))
  have hp := Family.series_lipschitz R.plane.nonlinear.bounds hr hu h₀
  have he := R.correction.periodic_difference hr hu h₀
  rw [Series.sum_zero R.plane.nonlinear.zero,sub_zero,sub_zero] at hp
  rw [Series.sum_zero R.correction.zero,sub_zero,sub_zero] at he
  have hw : D.L^(1-D.α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by linarith [D.period.hl]) (sub_nonpos.mpr D.ha.le)
  rw [Family.TorusResponse.apply,KernelData.Response.apply,driverPrice,add_mul,add_mul]
  refine (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add hl (hp.trans ?_))) (he.trans ?_))
  · exact mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (le_abs_self _)
      (Real.rpow_nonneg D.period.pos.le _)).trans
      (mul_le_of_le_one_right (abs_nonneg _) hw)) (norm_nonneg _)

theorem driver_bound (R : D.TorusResponse W μ)
    (hn : n+1 ≤ m) (u g : Strip W μ e m) (hu : ‖u‖ ≤ 1/32) :
    ‖Time.scaledX hn (R.apply u + g)‖ ≤ driverPrice D.toKernelData * ‖u‖ + ‖g‖ := by
  let M := (W.diff (domain e) (by omega : 0+n+1 ≤ m)).map μ
  refine (M.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    ((W.diff (domain e) (by omega : 0+n+1 ≤ m)).map_norm μ)).trans ?_)
  exact (norm_add_le _ _).trans (add_le_add (potential_bound R u hu) le_rfl)

theorem driver_size (R : D.TorusResponse W μ) (hn : n+1 ≤ m)
    {u g : Strip W μ e m} {B r : ℝ} (hs : B*r ≤ 1/32)
    (hu : ‖u‖ ≤ B*r) (hg : ‖g‖ ≤ B*r) :
    ‖Time.scaledX hn (R.apply u + g)‖ ≤ ((driverPrice D.toKernelData + 1)*B)*r := by
  refine (driver_bound R hn u g (hu.trans hs)).trans ?_
  rw [mul_assoc,add_mul,one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hu (driverPrice_nn _)) hg

end GsqgSingular.FirstProfile
