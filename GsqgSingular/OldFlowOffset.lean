/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowObservation

@[expose] public section

/-!
# Approximate recovery of the central matrix

The comparison tolerates the exponentially small mismatch of the
matrix at the origin on the wave interval. The full trial recovers
this matrix exactly. Here no equality at the origin is assumed.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real Filter MovingFrame Stretch
open OldField (Uniform Control Harmonic Solenoidal safe β₀ β₁)
set_option maxRecDepth 4096

variable {T a S t l Q q K J w α N μ r C A B β f ξ κ R : ℝ}
    {M D : ℝ → Mat} {F : Frame T M} {G : Frame T D} {P P' : Mat}
    {s ν : ℝ → ℝ} {U V : Velocity} {Z : Point → Point} {b g : Field}

theorem rotated_difference (ht : t ∈ Icc 0 T) (F : Frame T M) (P P' : Mat) :
    ‖rotated F t P - rotated F t P'‖ ≤ 4*‖P-P'‖ := by
  let e := F.e t
  have hr := OldField.norm_rotation (F.unit t ht)
  have ht' := OldField.norm_transpose (F.unit t ht)
  have he : rotated F t P - rotated F t P' = (transpose e).comp ((P-P').comp (rotation e)) := by
    apply ContinuousLinearMap.ext
    intro x
    let z := rotation e x
    change transpose e (P z - M t z) - transpose e (P' z - M t z) =
      transpose e (P z - P' z)
    rw [← map_sub,sub_sub_sub_cancel_right]
  rw [he]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_mul ht' ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left hr (norm_nonneg _))) (norm_nonneg _) zero_le_two).trans_eq ?_
  ring

theorem WaveDefect.offset (h : WaveDefect α l μ r N b g Z 0)
    (hμ : 1/2 ≤ μ) (hr : 0 ≤ r) (hP : ‖P - fderiv ℝ Z 0‖ ≤ 8*(l⁻¹)^400) :
    WaveDefect α l μ r (N+16) b g (fun x => P x + Z 0) 0 := by
  have hμ' : 0 ≤ μ := by linarith
  unfold WaveDefect Defect at h ⊢
  simp only [map_zero,zero_add,fderiv_add_const,ContinuousLinearMap.fderiv]
  refine ⟨h.1.trans ?_,?_⟩
  · exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by linarith : N ≤ N+16) (by positivity)) hμ'
  let L : Mat := μ • (fderiv ℝ (safe α b) 0 + r • fderiv ℝ (safe α g) 0)
  have h₁ : 8*(l⁻¹)^400 ≤ μ*(16*(l⁻¹)^400) := by
    linarith only [mul_le_mul_of_nonneg_right hμ (show 0 ≤ (l⁻¹)^400 by positivity)]
  have h₂ : 0 ≤ μ*((l⁻¹)^30*r) := by positivity
  calc
    ‖P-L‖ = ‖P-fderiv ℝ Z 0+(fderiv ℝ Z 0-L)‖ :=
      congrArg norm (sub_add_sub_cancel _ _ _).symm
    _ ≤ 8*(l⁻¹)^400 + μ*(N*((l⁻¹)^30*r+(l⁻¹)^400)) :=
      (norm_add_le _ _).trans (add_le_add hP h.2)
    _ ≤ _ := by linarith only [h₁,h₂]

theorem WaveDefect.central_close
    (h : WaveDefect α l (ν t) (wave l⁻¹ f (s t)) N b g (F.residual w U t) 0)
    (hb : OldField.Shear A b) (hg : Harmonic B ξ g)
    (ha : 1 < α) (hc : Control α C) (hu : Solenoidal (U t))
    (hclock : LateClock a T l⁻¹ f K s ν) (ht : t ∈ Icc a T)
    (h₀ : 0 ≤ a) (hw : 0 < w) (hν : 1/2 ≤ ν t)
    (hl : 1 ≤ l) (hN : 0 ≤ N)
    (hβ : |β₁ α g - β| ≤ N*(l⁻¹)^30) (hk : 2*N+C*(A+B)+32 ≤ K/2)
    (hD : ‖D t - fderiv ℝ (U t) 0‖ ≤ 2*(l⁻¹)^400) :
    WaveMatrix K (β₀ α b) β l f (s t) 1 ((ν t)⁻¹ • rotated F t (D t)) := by
  have ht' := Icc_subset_Icc_left h₀ ht
  have hd := residual_derivative F hw ht' (U := U) (hu.smooth.differentiable (by simp) 0)
  rw [map_zero] at hd
  have he : ‖rotated F t (D t) - fderiv ℝ (F.residual w U t) 0‖ ≤ 8*(l⁻¹)^400 := by
    rw [hd]
    exact (rotated_difference ht' F _ _).trans (by linarith only [hD])
  have h₁ : |(0:Point).2| ≤ (l⁻¹)^30 := by
    rw [Prod.snd_zero,abs_zero]
    positivity
  have hβ' := hβ.trans (mul_le_mul_of_nonneg_right
    (by linarith : N ≤ N+16) (show 0 ≤ (l⁻¹)^30 by positivity))
  have h' := h.offset hν (hclock.wave_upper ht).1 he
  have hm := h'.matrix hb hg ha hc hclock ht (by linarith only [hν]) hl h₁
    (by positivity) hβ' (by linarith only [hk])
  rw [Prod.fst_zero,mul_zero,Real.cos_zero,fderiv_add_const,ContinuousLinearMap.fderiv] at hm
  exact hm

end GsqgSingular.OldFlow
end
