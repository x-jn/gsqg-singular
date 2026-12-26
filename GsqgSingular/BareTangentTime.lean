/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentIntegral
public import GsqgSingular.FlowFamily
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Spatial derivatives of a time integral

All estimates are at fixed directions after the endpoint has been
chosen. Joint continuity of spatial derivatives suffices. Local bounds
on a unit spatial ball justify the exchange even for nonperiodic probes.
-/

noncomputable section
open Set MeasureTheory Filter Metric
open scoped ContDiff Topology
namespace GsqgSingular.BareTangent
open TorusFlow

variable {a b : ℝ}

section Vector

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F Q : ℝ → Point → E}

theorem time_continuous (hf : Family (fun s : Icc a b => F s)) (x : Point) :
    ContinuousOn (fun t => F t x) (Icc a b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact hf.continuous.comp (continuous_id.prodMk continuous_const)

theorem time_jet_continuous (hf : Family (fun s : Icc a b => F s)) (k : ℕ) (x : Point) :
    ContinuousOn (fun t => iteratedFDeriv ℝ k (F t) x) (Icc a b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact ((hf k).jet k le_rfl).comp (continuous_id.prodMk continuous_const)

theorem time_integral [CompleteSpace E] (hf : Family (fun s : Icc a b => F s)) (x : Point) :
    ContDiffAt ℝ ∞ (fun y => ∫ t in Icc a b, F t y) x ∧
    ∀ k, ∀ v : Fin k → Point, iteratedFDeriv ℝ k (fun y => ∫ t in Icc a b, F t y) x v =
      ∫ t in Icc a b, iteratedFDeriv ℝ k (F t) x v := by
  have hB (k : ℕ) : ∃ B : ℝ, ∀ t ∈ Icc a b, ∀ y ∈ ball x 1,
      ‖iteratedFDeriv ℝ k (F t) y‖ ≤ B := by
    obtain ⟨B,h⟩ := (isCompact_univ.prod (isCompact_closedBall x 1)).exists_bound_of_continuousOn
      ((hf k).jet k le_rfl).continuousOn
    exact ⟨B, fun t ht y hy => h (⟨t,ht⟩,y) ⟨trivial, ball_subset_closedBall hy⟩⟩
  choose B hb using hB
  have hmeas (k : ℕ) (y : Point) := (time_jet_continuous hf k y).aestronglyMeasurable
    (μ := volume) measurableSet_Icc
  have ht : HasFTaylorSeriesUpToOn ∞ (fun y => ∫ t in Icc a b, F t y)
      (fun y i => ∫ t in Icc a b, iteratedFDeriv ℝ i (F t) y) (ball x 1) := by
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound (μ := volume.restrict (Icc a b))
      (bound := fun i _ => B i) (F := fun y t => F t y)
      (p := fun y t => ftaylorSeries ℝ (F t) y) isOpen_ball
      (fun y _ i _ => hmeas i y) ?_ (fun _ _ => integrableOn_const measure_Icc_lt_top.ne) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t h y hy k _
      exact hb k t h y hy
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t h
      exact (hasFTaylorSeriesUpToOn_univ_iff.mpr (hf.slice ⟨t,h⟩).ftaylorSeries).mono
        (subset_univ _)
  have hx : x ∈ ball x 1 := mem_ball_self zero_lt_one
  refine ⟨ht.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hx), fun k v => ?_⟩
  have hi := (time_jet_continuous hf k x).integrableOn_compact (μ := volume) isCompact_Icc
  rw [← iteratedFDerivWithin_of_isOpen k isOpen_ball hx,
    ← ht.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := k) (by simp) isOpen_ball.uniqueDiffOn hx,
    ContinuousMultilinearMap.integral_apply hi]

variable [CompleteSpace E]

theorem time_smooth (hf : Family (fun s : Icc a b => F s)) :
    ContDiff ℝ ∞ (fun y => ∫ t in Icc a b, F t y) :=
  contDiff_iff_contDiffAt.mpr (fun x => (time_integral hf x).1)

theorem time_increment (hab : a ≤ b) (hf : Family (fun s : Icc a b => F s))
    (ha : ContDiff ℝ ∞ (Q a)) (hb : ContDiff ℝ ∞ (Q b))
    (hc : ∀ y, ContinuousOn (fun t => Q t y) (Icc a b))
    (hd : ∀ y, ∀ t ∈ Ioo a b, HasDerivAt (fun s => Q s y) (F t y) t)
    {k : ℕ} (x : Point) (v : Fin k → Point) :
    iteratedFDeriv ℝ k (Q b) x v - iteratedFDeriv ℝ k (Q a) x v =
      ∫ t in Icc a b, iteratedFDeriv ℝ k (F t) x v := by
  have h : Q b - Q a = fun y => ∫ t in Icc a b, F t y := by
    funext y
    rw [Pi.sub_apply, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hc y)
      (hd y) ((time_continuous hf y).intervalIntegrable_of_Icc hab)).symm
  rw [← sub_apply, ← iteratedFDeriv_sub_apply (hb.of_le (by simp)).contDiffAt
    (ha.of_le (by simp)).contDiffAt, h]
  exact (time_integral hf x).2 k v

end Vector

theorem time_estimate {F : ℝ → Field} {M : ℝ} (hab : a ≤ b)
    (hf : Family (fun s : Icc a b => F s)) {k : ℕ} (x : Point) (v : Fin k → Point)
    (hM : ∀ t ∈ Icc a b, |iteratedFDeriv ℝ k (F t) x v| ≤ M) :
    |iteratedFDeriv ℝ k (fun y => ∫ t in Icc a b, F t y) x v| ≤ (b-a) * M := by
  rw [(time_integral hf x).2 k v, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrableOn_const (C := M)
    (μ := volume) (s := Icc a b) measure_Icc_lt_top.ne) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs]
    exact hM t ht
  rw [setIntegral_const, Real.volume_real_Icc_of_le hab, smul_eq_mul]

end GsqgSingular.BareTangent
