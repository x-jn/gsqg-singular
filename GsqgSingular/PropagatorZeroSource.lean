module

public import GsqgSingular.WeightedStepSource
public import GsqgSingular.PropagatorMoving

@[expose] public section

/-! # Zero extension of a continuous source with a moving left endpoint

Compare the two sources on the later interval by restricting the
constant extension of the reference path. Outside their intersection
the missing part has length exactly the difference of the start times.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set MeasureTheory Filter
open WeightedStep (extend extend_on extend_sub extend_continuousOn curve)
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] {a s u t : ℝ}
    {N : C(Icc s 0,E)} {M : C(Icc u 0,E)}

/-- This is definitionally the common extension used for the outputs,
now restricted to the comparison interval. -/
def align (u : ℝ) (N : C(Icc s 0,E)) : C(Icc u 0,E) :=
  curve (extendLeft_continuousOn (extend_continuousOn N))

theorem extend_align (N : C(Icc s 0,E)) (ht : t ∈ Icc u 0) :
    extend (align u N) t = extend N (max s t) := extend_on _ ht

theorem extend_norm (N : C(Icc s 0,E)) (t : ℝ) : ‖extend N t‖ ≤ ‖N‖ := by
  by_cases ht : t ∈ Icc s 0
  · rw [extend_on _ ht]
    exact N.norm_coe_le_norm _
  rw [WeightedStep.extend,dite_eq_right ht,norm_zero]
  exact norm_nonneg _

theorem zeroExtend_integrable (N : C(Icc s 0,E)) : Integrable (extend N) volume := by
  have hi : IntegrableOn (extend N) (Icc s 0) volume :=
    (extend_continuousOn N).integrableOn_Icc
  have he := hi.integrable_indicator measurableSet_Icc
  have hs : Function.support (extend N) ⊆ Icc s 0 := by
    intro t ht
    by_contra h
    exact ht (dite_eq_right h)
  rwa [indicator_eq_self.mpr hs] at he

private theorem align_gap (N : C(Icc s 0,E)) (h : t ≤ 0) (u : ℝ) :
    ‖extend N t - extend (align u N) t‖ ≤
      (Ico (min s u) (max s u)).indicator (fun _ => ‖N‖) t := by
  have hn : 0 ≤ (Ico (min s u) (max s u)).indicator (fun _ => ‖N‖) t :=
    indicator_nonneg (fun _ _ => norm_nonneg _) _
  have hz (v : ℝ) (hv : ¬v ≤ t) (X : C(Icc v 0,E)) : extend X t = 0 :=
    dite_eq_right fun ht => hv ht.1
  by_cases hs : s ≤ t
  · by_cases hu : u ≤ t
    · rw [extend_align N ⟨hu,h⟩,max_eq_right hs,sub_self,norm_zero]
      exact hn
    have ht : t ∈ Ico (min s u) (max s u) :=
      ⟨(min_le_left _ _).trans hs,(lt_of_not_ge hu).trans_le (le_max_right _ _)⟩
    rw [hz _ hu,sub_zero,indicator_of_mem ht]
    exact extend_norm N t
  by_cases hu : u ≤ t
  · have ht : t ∈ Ico (min s u) (max s u) :=
      ⟨(min_le_right _ _).trans hu,(lt_of_not_ge hs).trans_le (le_max_left _ _)⟩
    rw [hz _ hs,zero_sub,norm_neg,extend_align N ⟨hu,h⟩,indicator_of_mem ht]
    exact extend_norm N _
  rw [hz _ hs,hz _ hu,sub_self,norm_zero]
  exact hn

theorem align_integral (ha : a ≤ 0) (N : C(Icc s 0,E)) (u : ℝ) :
    (∫ t in a..0, ‖extend N t - extend (align u N) t‖) ≤ |s-u| * ‖N‖ := by
  let R := Ico (min s u) (max s u)
  have hR : MeasurableSet R := measurableSet_Ico
  have hi : IntegrableOn (fun _ : ℝ => ‖N‖) R volume :=
    integrableOn_const (ne_of_lt measure_Ico_lt_top)
  have hF := hi.integrable_indicator hR
  have hG := ((zeroExtend_integrable N).sub (zeroExtend_integrable (align u N))).norm
  have hp : 0 ≤ᵐ[volume] R.indicator (fun _ => ‖N‖) :=
    .of_forall fun _ => indicator_nonneg (fun _ _ => norm_nonneg _) _
  have he : max s u - min s u = |s-u| := by
    rcases le_total s u with h|h
    · rw [max_eq_right h,min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    rw [max_eq_left h,min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
  refine (intervalIntegral.integral_mono_on ha hG.intervalIntegrable hF.intervalIntegrable
    (fun _ ht => align_gap N ht.2 u)).trans ?_
  rw [intervalIntegral.integral_of_le ha]
  refine (setIntegral_le_integral hF hp).trans_eq ?_
  rw [integral_indicator hR,setIntegral_const,smul_eq_mul]
  unfold R
  rw [Real.volume_real_Ico_of_le ((min_le_left _ _).trans (le_max_left _ _)),he]

theorem zeroExtend_distance (ha : a ≤ 0) (N : C(Icc s 0,E)) (M : C(Icc u 0,E)) :
    (∫ t in a..0, ‖extend N t - extend M t‖) ≤
      |s-u| * ‖N‖ + (0-a)*‖align u N - M‖ := by
  have hF := ((zeroExtend_integrable N).sub (zeroExtend_integrable M)).norm
  have hG := ((zeroExtend_integrable N).sub (zeroExtend_integrable (align u N))).norm
  have h₁ : IntervalIntegrable (fun t => ‖extend N t - extend (align u N) t‖) volume a 0 :=
    hG.intervalIntegrable
  have h₂ : IntervalIntegrable (fun _ => ‖align u N - M‖) volume a 0 := intervalIntegrable_const
  refine (intervalIntegral.integral_mono_on ha hF.intervalIntegrable (h₁.add h₂) ?_).trans ?_
  · intro t _
    refine (norm_sub_le_norm_sub_add_norm_sub _ (extend (align u N) t) _).trans
      (add_le_add le_rfl ?_)
    have he := extend_norm (align u N - M) t
    rw [extend_sub,Pi.sub_apply] at he
    exact he
  rw [intervalIntegral.integral_add h₁ h₂,intervalIntegral.integral_const,smul_eq_mul]
  exact add_le_add (align_integral ha N u) le_rfl

theorem zeroExtend_tendsto {I : Type*} {p : Filter I} {u' : I → ℝ}
    {N' : ∀ i, C(Icc (u' i) 0,E)} (ha : a ≤ 0)
    (hu : Tendsto u' p (𝓝 s))
    (hx : Tendsto (fun i => ‖align (u' i) N - N' i‖) p (𝓝 0)) :
    Tendsto (fun i => ∫ t in a..0, ‖extend N t - extend (N' i) t‖) p (𝓝 0) := by
  have h := (((tendsto_const_nhds (x := s)).sub hu).abs.mul_const ‖N‖).add
    (hx.const_mul (0-a))
  simp only [sub_self,abs_zero,zero_mul,mul_zero,add_zero] at h
  exact squeeze_zero (fun _ => intervalIntegral.integral_nonneg ha (fun _ _ => norm_nonneg _))
    (fun i => zeroExtend_distance ha N (N' i)) h

end GsqgSingular.Propagator
