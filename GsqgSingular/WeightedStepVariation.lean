/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepBackward

@[expose] public section

/-!
# Relative error for a perturbed backward eigenvector

The quantity propagated in the estimate is the time-dependent
vector multiplied by the inverse of its unperturbed growth. The
bound for a whole segment follows by taking a maximum on the closed
time interval.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set MeasureTheory Propagator Hyperplane

set_option maxHeartbeats 600000

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {a h K δ M Q : ℝ} {A : V →L[ℝ] V} {B : ℝ → V →L[ℝ] V} {d : V}
    (hA : ContinuousOn (fun _ => A) (Icc a (0:ℝ))) (hB : ContinuousOn B (Icc a 0))
    (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hg : ∀ {r t : ℝ}, r ∈ Icc a 0 → t ∈ Icc a 0 → t ≤ r →
      ∀ x, ‖flow hA r t x‖ ≤ K * Real.exp (h * (r-t)) * ‖x‖)
    (hb : ∀ r ∈ Icc a 0, ‖A - B r‖ ≤ δ)

include hK hδ hg hb in
theorem backward_difference (hM₀ : 0 ≤ M)
    (hM : ∀ r ∈ Icc a 0, Real.exp (h*r)*‖flow hB 0 r d‖ ≤ M)
    (t : ℝ) (ht : t ∈ Icc a 0) :
    Real.exp (h*t)*‖flow hA 0 t d - flow hB 0 t d‖ ≤ K*δ*(-a)*M := by
  have h₀ := right_mem_Icc.mpr (ht.1.trans ht.2)
  have hF : IntervalIntegrable (fun _ => (0 : V)) volume a 0 := intervalIntegrable_const
  have he := duhamel_sub hA hB hF hF h₀ ht
    (flow_solves hA h₀ d) (flow_solves hB h₀ d)
  simp only [sub_self,map_zero,zero_add,add_zero] at he
  have hi : ‖flow hA 0 t d - flow hB 0 t d‖ ≤
      K*δ*Real.exp (-(h*t))*M*|t-0| := by
    rw [he]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_ge ht.2]
    intro r hr
    have hr' : r ∈ Icc a 0 := ⟨ht.1.trans hr.1.le,hr.2⟩
    calc
      _ ≤ K * Real.exp (h * (r-t)) * ‖(A-B r) (flow hB 0 r d)‖ :=
        hg hr' ht hr.1.le _
      _ ≤ K * Real.exp (h * (r-t)) * (δ * ‖flow hB 0 r d‖) :=
        mul_le_mul_of_nonneg_left ((A-B r).le_of_opNorm_le (hb _ hr') _) (by positivity)
      _ = K*δ*Real.exp (-(h*t))*(Real.exp (h*r)*‖flow hB 0 r d‖) := by
        rw [show h*(r-t) = -(h*t)+h*r by ring,Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hM _ hr') (by positivity)

  have hc : Real.exp (h*t) * Real.exp (-(h*t)) = 1 := by
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  refine (mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le).trans ?_
  rw [sub_zero,abs_of_nonpos ht.2]
  calc
    _ = Real.exp (h*t) * Real.exp (-(h*t)) * (K*δ*(-t)*M) := by ring
    _ ≤ _ := by
      rw [hc,one_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (neg_le_neg ht.1) (mul_nonneg hK hδ)) hM₀

include hK hδ hg hb in
theorem backward_vector {θ : ℝ} (ha : a ≤ 0)
    (hd : A d = -h • d) (hθ : θ ∈ Icc (0:ℝ) 1) (hsmall : K*δ*(-a) ≤ θ/2)
    (t : ℝ) (ht : t ∈ Icc a 0) :
    ‖Real.exp (h*t) • flow hB 0 t d - d‖ ≤ θ*‖d‖ := by
  have h₀ := right_mem_Icc.mpr ha
  let Z := fun r => Real.exp (h*r) • flow hB 0 r d
  have hz : ContinuousOn Z (Icc a 0) := by
    have he : Continuous (fun r : ℝ => Real.exp (h*r)) := by fun_prop
    exact he.continuousOn.smul ((flow_continuousOn hB h₀).clm_apply continuousOn_const)
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,h₀⟩ hz.norm
  have hM (r : ℝ) (hr : r ∈ Icc a 0) : Real.exp (h*r)*‖flow hB 0 r d‖ ≤ ‖Z u‖ := by
    calc
      _ = ‖Z r‖ := by unfold Z; rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      _ ≤ _ := hmax hr
  have he (r : ℝ) (hr : r ∈ Icc a 0) : ‖Z r - d‖ ≤ θ/2 * ‖Z u‖ := by
    have h1 : Real.exp (h*r) • flow hA 0 r d = d := by
      rw [flow_eigen hA hd h₀ hr,sub_zero,neg_mul,smul_smul,← Real.exp_add,
        add_neg_cancel,Real.exp_zero,one_smul]
    have hh := backward_difference hA hB hK hδ hg hb (norm_nonneg (Z u)) hM r hr
    rw [← abs_of_pos (Real.exp_pos (h*r)),← Real.norm_eq_abs,← norm_smul,
      smul_sub,h1,norm_sub_rev] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))
  have hm : ‖Z u‖ ≤ 2*‖d‖ := by
    have hu' := (norm_sub_norm_le (Z u) d).trans (he u hu)
    linarith only [hu',mul_le_mul_of_nonneg_right hθ.2 (norm_nonneg (Z u))]
  exact (he t ht).trans ((mul_le_mul_of_nonneg_left hm (by linarith only [hθ.1])).trans_eq
    (by ring))

omit [CompleteSpace V] in
theorem weighted_norm {θ t : ℝ} {z : V} (ht : t ≤ 0)
    (hz : ‖Real.exp (h*t) • z - d‖ ≤ θ*‖d‖) :
    let e := Real.exp (h*|t|) * ‖d‖
    (1-θ)*e ≤ ‖z‖ ∧ ‖z‖ ≤ (1+θ)*e := by
  intro e
  have hn := (abs_norm_sub_norm_le _ _).trans hz
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),abs_le] at hn
  have he (b : ℝ) : Real.exp (h*t) * (b * e) = b * ‖d‖ := by
    unfold e
    rw [mul_left_comm,← mul_assoc (Real.exp _),← Real.exp_add,abs_of_nonpos ht,
      mul_neg,add_neg_cancel,Real.exp_zero,one_mul]
  constructor
  · apply le_of_mul_le_mul_left _ (Real.exp_pos (h*t))
    rw [he]
    linarith only [hn.1]
  · apply le_of_mul_le_mul_left _ (Real.exp_pos (h*t))
    rw [he]
    linarith only [hn.2]

end GsqgSingular.WeightedStep
