module

public import GsqgSingular.PropagatorDuhamel
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Quantitative dependence of the propagator and the forced path

The exponential estimate is only used at fixed frequency. For stability
one may instead supply any uniform bound on the unperturbed propagator.
The comparison estimates use integrated operator norms and L¹ errors.
In particular the varying generators need no common pointwise bound.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set MeasureTheory Filter
open scoped Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : ℝ → E →L[ℝ] E} {a b s t K M C : ℝ}
    {X Y F G : ℝ → E} {x y : E}

private theorem grow {f f' : ℝ → E} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hst : s ≤ t) (hf : ∀ u ∈ Icc a b, HasDerivWithinAt f (f' u) (Icc a b) u)
    (h0 : ‖f s‖ ≤ 1) (h : ∀ u ∈ Icc a b, ‖f' u‖ ≤ K * ‖f u‖) :
    ‖f t‖ ≤ Real.exp (K * (t - s)) := by
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have hc : ContinuousOn f (Icc s t) :=
    fun u hu => (hf u (hsub hu)).continuousWithinAt.mono hsub
  have hd : ∀ u ∈ Ico s t, HasDerivWithinAt f (f' u) (Ici u) u :=
    fun u hu => ((hf u (hsub (Ico_subset_Icc_self hu))).mono hsub).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hu)
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le (K := K) (ε := 0) hc hd h0
    (fun u hu => by simpa using h u (hsub (Ico_subset_Icc_self hu))) t (right_mem_Icc.mpr hst)
  simpa only [gronwallBound_ε0,one_mul] using hg

/-- Norm domination on any oriented subinterval of the reference interval. -/
theorem norm_integral_le_on {f : ℝ → E} {g : ℝ → ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hg : IntervalIntegrable g volume a b)
    (h : ∀ u ∈ Icc a b, ‖f u‖ ≤ g u) :
    ‖∫ u in s..t, f u‖ ≤ ∫ u in a..b, g u := by
  have hab := hs.1.trans hs.2
  have hsub := uIcc_subset_uIcc (Icc_subset_uIcc hs) (Icc_subset_uIcc ht)
  have hm := uIoc_subset_uIoc_of_uIcc_subset_uIcc hsub
  have hp (u : ℝ) (hu : u ∈ Icc a b) : 0 ≤ g u := (norm_nonneg _).trans (h u hu)
  have hp' : 0 ≤ᵐ[volume.restrict (Ι a b)] g := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    exact hp u (uIcc_of_le hab ▸ uIoc_subset_uIcc hu)
  refine (intervalIntegral.norm_integral_le_abs_of_norm_le ?_ (hg.mono_set hsub)).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    exact h u (uIcc_subset_Icc hs ht (uIoc_subset_uIcc hu))
  · simpa only [abs_of_nonneg (intervalIntegral.integral_nonneg hab hp)] using
      intervalIntegral.abs_integral_mono_interval hm hp' hg

variable [CompleteSpace E] (hA : ContinuousOn A (Icc a b))

/-- The ordinary exponential bound in both time directions, including
the zero-dimensional Banach space. -/
theorem norm_flow_le (hK : ∀ r ∈ Icc a b, ‖A r‖ ≤ K)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖flow hA s t‖ ≤ Real.exp (K * |t - s|) := by
  rcases le_total s t with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    refine grow hs ht h (flow_op_deriv hA hs) ?_ ?_
    · rw [flow_self_op hA hs]
      exact ContinuousLinearMap.norm_id_le
    · intro r hr
      exact ((A r).opNorm_comp_le _).trans
        (mul_le_mul_of_nonneg_right (hK r hr) (norm_nonneg _))
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    refine grow ht hs h (f := fun r => flow hA r t)
      (f' := fun r => -((flow hA r t).comp (A r)))
      (fun _ hr => flow_start_deriv hA hr ht) ?_ ?_
    · rw [flow_self_op hA ht]
      exact ContinuousLinearMap.norm_id_le
    · intro r hr
      rw [norm_neg, mul_comm K]
      exact ((flow hA r t).opNorm_comp_le _).trans
        (mul_le_mul_of_nonneg_left (hK r hr) (norm_nonneg _))

theorem flow_bound_exists :
    ∃ M : ℝ, 0 < M ∧ ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖flow hA s t‖ ≤ M := by
  obtain ⟨K,hK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (flow_joint_continuousOn hA)
  exact ⟨max 1 K, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun s hs t ht => (hK (s,t) ⟨hs,ht⟩).trans (le_max_right _ _)⟩

/-- Apply a uniform bound on the propagator directly to an L¹ source. -/
theorem norm_duhamel_le
    (hP : ∀ r ∈ Icc a b, ‖flow hA r t‖ ≤ M)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hF : IntervalIntegrable F volume a b) (hX : Solves A F a b s x X) :
    ‖X t‖ ≤ M * (‖x‖ + ∫ r in a..b, ‖F r‖) := by
  rw [duhamel hA hs ht hF hX, mul_add]
  refine (norm_add_le _ _).trans (add_le_add ((flow hA s t).le_of_opNorm_le (hP s hs) _) ?_)
  rw [← intervalIntegral.integral_const_mul]
  exact norm_integral_le_on hs ht (hF.norm.const_mul M)
    (fun r hr => (flow hA r t).le_of_opNorm_le (hP r hr) _)

/-- The generator difference is paid along the second path only. -/
theorem norm_sub_le (hB : ContinuousOn B (Icc a b))
    (hF : IntervalIntegrable F volume a b) (hG : IntervalIntegrable G volume a b)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hX : Solves A F a b s x X) (hY : Solves B G a b s y Y)
    (hM : 0 ≤ M) (hP : ∀ r ∈ Icc a b, ‖flow hA r t‖ ≤ M)
    (hC : ∀ r ∈ Icc a b, ‖Y r‖ ≤ C) :
    ‖X t - Y t‖ ≤ M * (‖x - y‖ + (C * (∫ r in a..b, ‖A r - B r‖) +
      ∫ r in a..b, ‖F r - G r‖)) := by
  have hAB : IntervalIntegrable (fun r => ‖A r - B r‖) volume a b :=
    (hA.sub hB).norm.intervalIntegrable_of_Icc (hs.1.trans hs.2)
  have hFG := (hF.sub hG).norm
  rw [duhamel_sub hA hB hF hG hs ht hX hY, mul_add M]
  refine (norm_add_le _ _).trans
    (add_le_add ((flow hA s t).le_of_opNorm_le (hP s hs) _) ?_)
  rw [← intervalIntegral.integral_const_mul C, ← intervalIntegral.integral_add
    (hAB.const_mul C) hFG, ← intervalIntegral.integral_const_mul M]
  apply norm_integral_le_on hs ht (((hAB.const_mul C).add hFG).const_mul M)
  intro r hr
  refine ((flow hA r t).le_of_opNorm_le (hP r hr) _).trans (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add ?_ le_rfl)) hM)
  rw [mul_comm C]
  exact ((A r - B r).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hC r hr) (norm_nonneg _))

end GsqgSingular.Propagator
