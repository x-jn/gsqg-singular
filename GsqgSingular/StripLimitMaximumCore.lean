/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.StripLimit
public import GsqgSingular.PVCommutator

@[expose] public section

/-!
# Recovering the velocity derivative from exterior kernels

For a smooth periodic scalar the first spatial derivatives of the
truncated inner velocity tend to zero at the origin as the cutoff
shrinks. Commuting the derivative onto the scalar leaves a bounded
derivative against a potential of order |z|⁻ᵅ.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
namespace GsqgSingular.StripLimit.MaxKernel
open PV PV.Convolution GlobalEnergy Synthesis

variable {α d : ℝ} {f : Field}

def identity : Point →L[ℝ] Point := ContinuousLinearMap.id ℝ Point

theorem identity_radius (z : Point) : radius (identity z) = radius z := rfl

theorem periodic_bounded (hf : SmoothPeriodic f) : ∃ K : ℝ, ∀ x, |f x| ≤ K := by
  let p : SmoothStability.Smooth := ⟨f,hf⟩
  refine ⟨‖SmoothStability.onCell p‖,fun x => ?_⟩
  obtain ⟨y,hy,k,rfl⟩ := Quotient.exists_cell x
  rw [hf.2, ← Real.norm_eq_abs]
  exact (SmoothStability.onCell p).norm_coe_le_norm ⟨y,hy⟩

def localAction (α d : ℝ) (i : Bool) := action (scaled α 1 (mask d identity) i)

/-- Uniform bound for the missing potential at one point. -/
theorem action_bound (ha : 1 < α) (hu : α < 2) (hf : SmoothPeriodic f)
    (i : Bool) (hd : 0 < d) {K : ℝ} (hK : ∀ x, |fderiv ℝ f x (axis (!i))| ≤ K) :
    |localAction α d i f 0| ≤
      (|PV.coefficient α / α| * K) * nearMass α (2*d) := by
  have hd' : 0 < 2*d := by positivity
  have hi := (integrable_indicator_iff (core_measurable (2*d))).mpr
    ((near_integrable hu hd').const_mul (|PV.coefficient α / α| * K))
  have hb (z : Point) :
      ‖(mask d identity * green α) z * fderiv ℝ f (0-z) (axis (!i))‖ ≤
        (core (2*d)).indicator
          (fun y => (|PV.coefficient α / α| * K) * radius y ^ (-α)) z := by
    rw [Pi.mul_apply, Real.norm_eq_abs]
    by_cases hz : z ∈ core (2*d)
    · rw [indicator_of_mem hz, green_eq, abs_mul, abs_mul, abs_mul, abs_neg,
        abs_of_nonneg (Real.rpow_nonneg (radius_nonneg _) _)]
      have hm : |mask d identity z| ≤ 1 := square_le _
      have hp : 0 ≤ |PV.coefficient α / α| * radius z ^ (-α) :=
        mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (radius_nonneg z) _)
      refine (mul_le_mul (mul_le_of_le_one_left hp hm) (hK _)
        (abs_nonneg _) hp).trans_eq ?_
      ring
    · have h₀ : mask d identity z = 0 := by
        apply square_zero
        change 2 ≤ radius (d⁻¹ • identity z)
        rw [radius_smul, abs_of_pos (inv_pos.mpr hd), identity_radius, le_inv_mul_iff₀ hd]
        linarith only [lt_of_not_ge (show ¬ radius z ≤ 2*d from hz)]
      rw [indicator_of_notMem hz, h₀, zero_mul, zero_mul, abs_zero]
  have hv := norm_integral_le_of_norm_le hi (Eventually.of_forall hb)
  rw [integral_indicator (core_measurable (2*d)), integral_const_mul, near_integral hu hd',
    Real.norm_eq_abs] at hv
  rw [localAction, square_integral ha hu zero_lt_one hd identity_radius
    (hf.1.of_le (by simp)), Real.one_rpow, mul_one, abs_mul,
    show |(if i then (1:ℝ) else -1)| = 1 by cases i <;> simp, one_mul]
  exact hv

theorem action_limit (ha : 1 < α) (hu : α < 2) (hf : SmoothPeriodic f) (i : Bool) :
    Tendsto (fun d => localAction α d i f 0) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨K,hK⟩ := periodic_bounded (Decay.smooth_periodic_deriv hf (axis (!i)))
  have hc : Continuous (fun d => (|PV.coefficient α / α| * K) * nearMass α (2*d)) := by
    unfold nearMass
    exact continuous_const.mul (continuous_const.mul
      (((continuous_const.mul continuous_id).rpow_const
        (fun _ => Or.inr (sub_nonneg.mpr hu.le))).div_const _))
  have hlim := (hc.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have ht : Tendsto (fun d => (|PV.coefficient α / α| * K) * nearMass α (2*d))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [nearMass, mul_zero, Real.zero_rpow (sub_pos.mpr hu).ne', zero_div] using
      hlim
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [self_mem_nhdsWithin] with d hd
  rw [Real.norm_eq_abs]
  exact action_bound ha hu hf i hd hK

def entry (u : Point → Point) (i j : Bool) :=
  fderiv ℝ (fun y => component i (u y)) 0 (axis j)

theorem exterior_entry (ha : 1 < α) (hu : α < 2) (hf : SmoothPeriodic f)
    (i j : Bool) (hd : 0 < d) :
    entry (exteriorVelocity α d identity f) i j =
      entry (velocity α f) i j - localAction α d i (step 1 j f) 0 := by
  obtain ⟨_,_,h⟩ := square_operator ha hu
  have hop := h 1 one_pos d hd identity identity_radius i
  have he (x : Point) : component i (exteriorVelocity α d identity f x) =
      component i (velocity α f x) - localAction α d i f x := by
    rw [exteriorVelocity_eq ha hu hd identity_radius hf]
    cases i <;> rfl
  have hv : DifferentiableAt ℝ (fun y => component i (velocity α f y)) 0 := by
    have hv' := (velocity_smooth hu.le hf).differentiable (by simp) 0
    cases i
    · exact hv'.fst
    · exact hv'.snd
  have hs : DifferentiableAt ℝ (localAction α d i f) 0 :=
    (hop.reg hf).1.differentiable (by simp) 0
  have hc := congrFun (hop.commute hf j) 0
  rw [step_apply, one_mul] at hc
  rw [entry, funext he, fderiv_fun_sub hv hs]
  exact congrArg (entry (velocity α f) i j - ·) hc

theorem entry_limit (ha : 1 < α) (hu : α < 2) (hf : SmoothPeriodic f)
    (i j : Bool) :
    Tendsto (fun d => entry (exteriorVelocity α d identity f) i j) (𝓝[>] (0:ℝ))
      (𝓝 (entry (velocity α f) i j)) := by
  have hlim := (action_limit ha hu (step_reg hf 1 j) i).const_sub (entry (velocity α f) i j)
  rw [sub_zero] at hlim
  exact hlim.congr' (eventually_mem_nhdsWithin.mono fun _ hd =>
    (exterior_entry ha hu hf i j hd).symm)

end GsqgSingular.StripLimit.MaxKernel
