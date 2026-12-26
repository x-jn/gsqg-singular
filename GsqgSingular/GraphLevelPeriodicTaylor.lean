/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelMode
public import GsqgSingular.GraphKernelExpansion
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Real Taylor expansion of the periodic Green correction

The primitive has no singular section in the observed vertical interval.
The Lagrange remainder is bounded by a summable geometric sequence even
when the horizontal displacement is zero.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Real ContDiff Topology Interval

namespace GsqgSingular.GraphLevel.ErrorMode
open GraphKernel (primitive strip tailMass Small displacement)

variable {α L δ r v t : ℝ}

theorem Period.ratio (H : Period α L δ) : errorRatio L ≤ 4 := by
  rw [errorRatio, div_le_iff₀ (half_pos H.pos)]
  linarith [H.hl,Real.pi_lt_d2]

theorem deriv_kernel (H : Period α L δ) (r : ℝ) (hv : |v| ≤ 4) (n : ℕ) :
    DifferentiableAt ℝ (iteratedDeriv n (periodError α L δ r)) v :=
  (periodError_hasDerivAt H.ha H.hb H.hd H.hl H.hs r hv n).differentiableAt

theorem continuous_kernel (H : Period α L δ) (r : ℝ) (hv : |v| ≤ 4) :
    ContinuousAt (periodError α L δ r) v := by
  simpa only [iteratedDeriv_zero] using (deriv_kernel H r hv 0).continuousAt

theorem primitive_deriv (H : Period α L δ) (r : ℝ) (hv : |v| ≤ 4) :
    HasDerivAt (primitive (periodError α L δ) r) (periodError α L δ r v) v := by
  have hc : ContinuousOn (periodError α L δ r) (uIcc 0 v) := by
    intro u hu
    have hb : u ∈ Icc (-4:ℝ) 4 := uIcc_subset_Icc
      (by constructor <;> norm_num) (abs_le.mp hv) hu
    exact (continuous_kernel H r (abs_le.mpr hb)).continuousWithinAt
  have hm := (periodError_strip H.ha H.hb H.hd L).measurable.comp
    (f := fun u : ℝ => (r,u)) (by fun_prop)
  exact intervalIntegral.integral_hasDerivAt_right hc.intervalIntegrable
    hm.stronglyMeasurable.stronglyMeasurableAtFilter (continuous_kernel H r hv)

theorem primitive_iterated (H : Period α L δ) (r : ℝ) (hv : |v| < 4) (n : ℕ) :
    iteratedDeriv (n+1) (primitive (periodError α L δ) r) v =
      iteratedDeriv n (periodError α L δ r) v := by
  rw [iteratedDeriv_succ']
  have he : deriv (primitive (periodError α L δ) r) =ᶠ[𝓝 v] periodError α L δ r := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hv)] with u hu
    exact (primitive_deriv H r (le_of_lt hu)).deriv
  exact he.iteratedDeriv_eq n

theorem primitive_smooth (H : Period α L δ) (r : ℝ) (n : ℕ) :
    ContDiffOn ℝ n (primitive (periodError α L δ) r) {u : ℝ | |u| < 4} := by
  let V := {u : ℝ | |u| < 4}
  have ho : IsOpen V := isOpen_lt continuous_abs continuous_const
  have hd (j : ℕ) : DifferentiableOn ℝ (iteratedDeriv j (periodError α L δ r)) V :=
    fun _ hu => (deriv_kernel H r (le_of_lt hu) j).differentiableWithinAt
  have hs (m j : ℕ) : ContDiffOn ℝ m (iteratedDeriv j (periodError α L δ r)) V := by
    induction m generalizing j with
    | zero => simpa only [Nat.cast_zero,contDiffOn_zero] using (hd j).continuousOn
    | succ m ih =>
      rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen ho]
      refine ⟨hd j,by simp,?_⟩
      simpa only [iteratedDeriv_succ] using ih (j+1)
  have hp : DifferentiableOn ℝ (primitive (periodError α L δ) r) V :=
    fun _ hu => (primitive_deriv H r (le_of_lt hu)).differentiableAt.differentiableWithinAt
  cases n with
  | zero => simpa only [Nat.cast_zero,contDiffOn_zero] using hp.continuousOn
  | succ n =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen ho]
    refine ⟨hp,by simp,?_⟩
    have hK : ContDiffOn ℝ n (periodError α L δ r) V := by
      simpa only [iteratedDeriv_zero] using hs n 0
    exact hK.congr fun _ hu => (primitive_deriv H r (le_of_lt hu)).deriv

def primitiveTerm (α L δ r v t : ℝ) (n : ℕ) : ℝ :=
  iteratedDeriv n (periodError α L δ r) v * t^(n+1) / (n+1).factorial

theorem primitiveTerm_bound (H : Period α L δ) (r : ℝ) (hv : |v| ≤ 4) (t : ℝ) (n : ℕ) :
    |primitiveTerm α L δ r v t n| ≤
      errorSize α * |t| * GraphKernel.tail α (L/2) r * (errorRatio L * |t|)^n := by
  rw [primitiveTerm,abs_div,abs_mul,abs_pow,abs_of_pos (by positivity : 0 < ((n+1).factorial:ℝ))]
  have hp : (n.factorial:ℝ) ≤ ((n+1).factorial:ℝ) :=
    by exact_mod_cast Nat.factorial_le (Nat.le_succ n)
  have hn : 0 < (n.factorial:ℝ) := by positivity
  have hK := periodError_bound H.ha H.hb H.hd H.hl H.hs r hv n
  have hK0 := (abs_nonneg _).trans hK
  calc
    _ ≤ (errorSize α * errorRatio L ^ n * n.factorial * GraphKernel.tail α (L/2) r) * |t|^(n+1) /
        (n.factorial:ℝ) := by gcongr
    _ = _ := by rw [pow_succ,mul_pow]; field_simp

theorem primitive_remainder (H : Period α L δ) (r : ℝ) (hv : |v| ≤ 3)
    (ht : |t| ≤ 1/8) (n : ℕ) :
    |primitive (periodError α L δ) r (v+t) - primitive (periodError α L δ) r v -
      ∑ j ∈ Finset.range n, primitiveTerm α L δ r v t j| ≤
      errorSize α * |t| * GraphKernel.tail α (L/2) r * (errorRatio L * |t|)^n := by
  by_cases h0 : t = 0
  · simp [h0,primitiveTerm]
  let F := primitive (periodError α L δ) r
  have hne : v ≠ v+t := by intro he; apply h0; linarith
  have hi : uIcc v (v+t) ⊆ {u : ℝ | |u| < 4} := by
    have hv' : |v+t| ≤ 3+1/8 := (abs_add_le _ _).trans (add_le_add hv ht)
    intro u hu
    have hu' : |u| ≤ 3+1/8 := abs_le.mpr
      (uIcc_subset_Icc (abs_le.mp (by linarith : |v| ≤ 3+1/8)) (abs_le.mp hv') hu)
    exact hu'.trans_lt (by norm_num)
  have hs : ContDiffOn ℝ (n+1) F (uIcc v (v+t)) := by
    simpa only [Nat.cast_succ] using (primitive_smooth H r (n+1)).mono hi
  obtain ⟨u,hu,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne hs
  have hu' : |u| < 4 := hi (Ioo_subset_Icc_self hu)
  have hv' : |v| < 4 := hv.trans_lt (by norm_num)
  have hpoly : taylorWithinEval F n (uIcc v (v+t)) v (v+t) =
      F v + ∑ j ∈ Finset.range n, primitiveTerm α L δ r v t j := by
    rw [taylor_within_apply,Finset.sum_range_succ',add_comm]
    simp only [Nat.factorial_zero,Nat.cast_one,inv_one,pow_zero,mul_one,one_smul,
      iteratedDerivWithin_zero,add_sub_cancel_left]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hF : ContDiffAt ℝ (↑(j+1:ℕ)) F v :=
      (primitive_smooth H r (j+1)).contDiffAt
        (isOpen_lt continuous_abs continuous_const |>.mem_nhds hv')
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne) hF left_mem_uIcc]
    unfold F
    rw [primitive_iterated H r hv',primitiveTerm,smul_eq_mul]
    ring
  rw [hpoly,add_sub_cancel_left] at he
  unfold F at he
  rw [primitive_iterated H r hu'] at he
  rw [sub_sub,he]
  exact primitiveTerm_bound H r hu'.le t n

theorem primitive_series (H : Period α L δ) (r : ℝ) (hv : |v| ≤ 3) (ht : |t| ≤ 1/8) :
    HasSum (primitiveTerm α L δ r v t)
      (primitive (periodError α L δ) r (v+t) - primitive (periodError α L δ) r v) := by
  have hr := errorRatio_pos H.pos
  have hn : 0 ≤ errorRatio L * |t| := by positivity
  have hu : errorRatio L * |t| < 1 := by
    have h := mul_le_mul H.ratio ht (abs_nonneg t) (by norm_num)
    linarith
  have hs : Summable (fun n => ‖primitiveTerm α L δ r v t n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => (Real.norm_eq_abs _).trans_le (primitiveTerm_bound H r (by linarith : |v| ≤ 4) t n))
      ((summable_geometric_of_lt_one hn hu).mul_left _)
  apply (hasSum_iff_tendsto_nat_of_summable_norm hs).mpr
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun n : ℕ =>
    errorSize α * |t| * GraphKernel.tail α (L/2) r * (errorRatio L * |t|)^n)
    (fun _ => norm_nonneg _) ?_ ?_
  · intro n
    rw [norm_sub_rev, Real.norm_eq_abs]
    exact primitive_remainder H r hv ht n
  · simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hn hu).const_mul
        (errorSize α * |t| * GraphKernel.tail α (L/2) r)

end GsqgSingular.GraphLevel.ErrorMode
