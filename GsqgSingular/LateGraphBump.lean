/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.PVCommutator
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# The normalized bump and the real-line window in (pk:cut)

In the coordinate x/Δ the bump is supported in [-1/8,1/8].
The derivative of the convolution is the difference of its two translates.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff
namespace GsqgSingular.LateGraph
open PV.Convolution (taper taper_mem taper_one taper_zero taper_even)
open PV.Convolution.Growth (Gevrey taper_gevrey)

def raw (x : ℝ) := taper (8*x)

theorem raw_gevrey : Gevrey univ raw :=
  taper_gevrey.linear ((8 : ℝ) • ContinuousLinearMap.id ℝ ℝ)

theorem raw_nonneg (x : ℝ) : 0 ≤ raw x := (taper_mem _).1

theorem raw_zero {x : ℝ} (hx : 1/8 ≤ |x|) : raw x = 0 := by
  apply taper_zero
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  linarith

theorem raw_compact : HasCompactSupport raw := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(1/8 : ℝ)) (b := 1/8))
  intro x hx
  exact abs_le.mp (le_of_not_gt fun h => hx (raw_zero h.le))

theorem raw_pos : 0 < ∫ x, raw x := by
  have hc := (contDiffOn_univ.mp raw_gevrey.1).continuous
  refine integral_pos_of_integrable_nonneg_ne_zero hc
    (hc.integrable_of_hasCompactSupport raw_compact) raw_nonneg (x := 0) ?_
  rw [raw, taper_one (by norm_num)]
  exact one_ne_zero

def bump (x : ℝ) := raw x / (∫ t, raw t)

theorem bump_gevrey : Gevrey univ bump := by
  unfold bump
  simp_rw [div_eq_mul_inv]
  exact Gevrey.mul isOpen_univ raw_gevrey (Gevrey.const _ _)

theorem bump_smooth : ContDiff ℝ ∞ bump := contDiffOn_univ.mp bump_gevrey.1

theorem bump_even : Function.Even bump := by
  intro x
  simp only [bump, raw, mul_neg, taper_even]

theorem bump_nonneg (x : ℝ) : 0 ≤ bump x := div_nonneg (raw_nonneg x) raw_pos.le

theorem bump_zero {x : ℝ} (hx : 1/8 ≤ |x|) : bump x = 0 := by
  rw [bump, raw_zero hx, zero_div]

theorem bump_active {x : ℝ} (hx : bump x ≠ 0) : |x| < 1/8 :=
  lt_of_not_ge fun h => hx (bump_zero h)

theorem bump_compact : HasCompactSupport bump := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(1/8 : ℝ)) (b := 1/8))
  exact fun _ hx => abs_le.mp (bump_active hx).le

theorem bump_integrable : Integrable bump :=
  bump_smooth.continuous.integrable_of_hasCompactSupport bump_compact

theorem bump_mass : (∫ t, bump t) = 1 := by
  unfold bump
  rw [integral_div, div_self raw_pos.ne']

def window (M x : ℝ) := ∫ t in x-M..x+M, bump t

theorem window_convolution (M x : ℝ) :
    window M x = ∫ t in -M..M, bump (x-t) := by
  rw [intervalIntegral.integral_comp_sub_left, sub_neg_eq_add, window]

theorem window_even (M : ℝ) : Function.Even (window M) := by
  intro x
  unfold window
  rw [show -x-M = -(x+M) by ring, show -x+M = -(x-M) by ring,
    ← intervalIntegral.integral_comp_neg]
  simp only [bump_even _]

theorem window_range {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : window M x ∈ Icc (0:ℝ) 1 := by
  rw [window, intervalIntegral.integral_of_le (show x-M ≤ x+M by linarith)]
  exact ⟨integral_nonneg bump_nonneg,
    (setIntegral_le_integral bump_integrable (Eventually.of_forall bump_nonneg)).trans_eq bump_mass⟩

theorem window_one {M x : ℝ} (hx : |x| ≤ M-1/8) : window M x = 1 := by
  rw [window, intervalIntegral.integral_eq_integral_of_support_subset, bump_mass]
  intro t ht
  obtain ⟨hl,hr⟩ := abs_lt.mp (bump_active ht)
  rw [abs_le] at hx
  exact ⟨by linarith,by linarith⟩

theorem window_zero {M x : ℝ} (hM : 0 ≤ M) (hx : M+1/8 ≤ |x|) : window M x = 0 := by
  rw [window, intervalIntegral.integral_of_le (show x-M ≤ x+M by linarith)]
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => bump_zero ?_
  rcases le_abs.mp hx with h|h
  · exact le_abs.mpr (.inl (by linarith [ht.1]))
  · exact le_abs.mpr (.inr (by linarith [ht.2]))

theorem window_support {M : ℝ} (hM : 0 ≤ M) :
    Function.support (window M) ⊆ Icc (-(M+1/8)) (M+1/8) :=
  fun _ hx => abs_le.mp (le_of_not_gt fun h => hx (window_zero hM h.le))

theorem window_compact {M : ℝ} (hM : 0 ≤ M) : HasCompactSupport (window M) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (window_support hM)

private def primitive (x : ℝ) := ∫ t in (0:ℝ)..x, bump t

private theorem primitive_deriv (x : ℝ) : HasDerivAt primitive (bump x) x := by
  have hc := bump_smooth.continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem window_deriv (M x : ℝ) :
    HasDerivAt (window M) (bump (x+M) - bump (x-M)) x := by
  have he : window M = fun u => primitive (u+M) - primitive (u-M) := by
    funext u
    rw [eq_sub_iff_add_eq, add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals
      (bump_smooth.continuous.intervalIntegrable _ _) (bump_smooth.continuous.intervalIntegrable _ _)
  rw [he]
  simpa only [Function.comp_def, mul_one, Pi.sub_def] using!
    ((primitive_deriv (x+M)).comp x ((hasDerivAt_id' x).add_const M)).sub
      ((primitive_deriv (x-M)).comp x ((hasDerivAt_id' x).sub_const M))

theorem window_smooth (M : ℝ) : ContDiff ℝ ∞ (window M) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (window_deriv M x).differentiableAt, ?_⟩
  rw [show deriv (window M) = fun x => bump (x+M) - bump (x-M) from
    funext fun x => (window_deriv M x).deriv]
  exact (bump_smooth.comp (contDiff_id.add contDiff_const)).sub
    (bump_smooth.comp (contDiff_id.sub contDiff_const))

end GsqgSingular.LateGraph
