/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldGraph

@[expose] public section

/-!
# Positive shear of the exact normalized strip

The shape of the first bump gives the sign directly. The calculation
uses the full plane kernel outside its inactive central region.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace GsqgSingular.OldField
open GraphLevel PV Stretch
open PV.Convolution (correction_eq_physical physicalKernel_eq correction_smooth)

variable {α e : ℝ} {φ : ℝ → ℝ}

theorem density_inner (hp : Band.Bump e φ) (he : e ≤ 1/10)
    (y : ℝ) (hy : |y| ≤ 1/2) : signedDensity φ y = 0 := by
  have hz (w : ℝ) (hw : |w| ≤ 1/2) : φ w = 0 := by
    by_contra h
    linarith only [he,(abs_lt.mp ((hp.active w).mp h)).1,(abs_le.mp hw).2]
  simp [signedDensity,hz y hy,hz (-y) (by rwa [abs_neg])]

theorem density_signed (hp : Band.Bump e φ) (he : e ≤ 1/10) (y : ℝ) :
    0 ≤ y*signedDensity φ y := by
  rcases le_total y 0 with hy|hy
  · rw [signedDensity,hp.left_zero he hy]
    exact mul_nonneg_of_nonpos_of_nonpos hy (by simp [sq_nonneg])
  · rw [signedDensity,hp.left_zero he (neg_nonpos.mpr hy),zero_pow (by decide : 2 ≠ 0),sub_zero]
    exact mul_nonneg hy (sq_nonneg _)

theorem density_bounds (hp : Band.Bump e φ) (he : e ≤ 1/10) :
    ∃ A : ℝ, 0 < A ∧ ∀ y, |signedDensity φ y| ≤ A := by
  obtain ⟨A,hA⟩ := (isCompact_Icc (a := (-2:ℝ)) (b := 2)).exists_bound_of_continuousOn
    (signedDensity_smooth hp).continuous.continuousOn
  refine ⟨1+|A|,by positivity,fun y => ?_⟩
  by_cases hy : |y| ≤ 2
  · exact (hA y (abs_le.mp hy)).trans (by linarith [le_abs_self A])
  have hz (w : ℝ) (hw : ¬ |w| ≤ 2) : φ w = 0 := by
    by_contra h
    apply hw
    exact abs_le.mpr ⟨by linarith [(abs_lt.mp ((hp.active w).mp h)).1],
      by linarith [(abs_lt.mp ((hp.active w).mp h)).2]⟩
  rw [signedDensity,hz y hy,hz (-y) (by rwa [abs_neg]),sub_self,abs_zero]
  positivity

theorem shear_identity (ha : 1 < α) (hp : Band.Bump e φ) (he : e ≤ 1/10) :
    Integrable (fun z : Point => localK α false z * signedDensity φ z.2) ∧
    β₀ α (strip φ) = ∫ z : Point, localK α false z * signedDensity φ z.2 := by
  obtain ⟨A,hA,hp'⟩ := density_bounds hp he
  obtain ⟨_,_,_,_,hk⟩ := kernels ha
  have hi := (hk false).1.integrable
  let F := fun (t : ℝ) (z : Point) => localK α false z * Band.b φ (t-z.2)
  let G := fun (t : ℝ) (z : Point) => localK α false z * -signedDensity φ (t-z.2)
  have hc : Continuous (localK α false) := (correction_smooth α 1 small_pos identity_radius false).continuous
  have hF (t) : Continuous (F t) :=
    hc.mul (hp.b_smooth.continuous.comp (continuous_const.sub continuous_snd))
  have hG (t) : Continuous (G t) :=
    hc.mul (((signedDensity_smooth hp).continuous.comp
      (continuous_const.sub continuous_snd)).neg)
  have hb := strip_shear hp he
  have hf : Integrable (F 0) := by
    refine hi.mono (hF 0).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [show F 0 z = localK α false z * Band.b φ (0-z.2) from rfl,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb.bound (0,0-z.2))
  have hd (z : Point) (t : ℝ) : HasDerivAt (fun s => F s z) (G t z) t := by
    have h := ((hp.b_deriv (t-z.2)).comp t ((hasDerivAt_id' t).sub_const z.2)).const_mul
      (localK α false z)
    simpa only [F,G,signedDensity,neg_sub,mul_one,Function.comp_def] using h
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one)
    (Eventually.of_forall fun t => (hF t).aestronglyMeasurable) hf (hG 0).aestronglyMeasurable
    (bound := fun z => ‖localK α false z‖ * A)
    (Eventually.of_forall fun z t _ => by
      unfold G
      rw [norm_mul,norm_neg,Real.norm_eq_abs (signedDensity _ _)]
      exact mul_le_mul_of_nonneg_left (hp' _) (norm_nonneg _))
    (hi.norm.mul_const A) (Eventually.of_forall fun z t _ => hd z t)
  have hG₀ : G 0 = (fun z : Point => localK α false z * signedDensity φ z.2) := by
    funext z
    simp [G,signedDensity_odd]
  rw [hG₀] at hh
  have hline : HasDerivAt (fun t : ℝ => ((0,t) : Point)) ((0,1) : Point) 0 :=
    (hasDerivAt_const _ (0:ℝ)).prodMk (hasDerivAt_id' _)
  have hs := ((hb.smooth ha).differentiable (by simp) (0,0)).hasFDerivAt.fst.comp_hasDerivAt
    0 hline
  have hβ : HasDerivAt (fun t => ∫ z, F t z) (β₀ α (strip φ)) 0 := hs
  exact ⟨hh.1,hβ.unique hh.2⟩

theorem shear_positive (ha : 1 < α) (hu : α < 2) (hp : Band.Bump e φ)
    (he : e ≤ 1/10) (he' : 0 < e) : 0 < β₀ α (strip φ) := by
  obtain ⟨hi,hh⟩ := shear_identity ha hp he
  rw [hh]
  have heq (z : Point) : localK α false z * signedDensity φ z.2 =
      (-PV.coefficient α)*radius z^(-2-α)*(z.2*signedDensity φ z.2) := by
    by_cases hz : |z.2| ≤ 1/2
    · rw [density_inner hp he _ hz]
      ring
    have h : 2*small < radius z := by
      have hh' : |z.2| ≤ radius z := (norm_snd_le z).trans (norm_le_radius _)
      unfold small
      linarith
    rw [localK,(correction_eq_physical α small_pos identity_radius false h).eq_of_nhds,
      physicalKernel_eq]
    change PV.coefficient α * (radius z^(-2-α)*(-z.2)) * _ = _
    ring
  have hc : Continuous (localK α false) := (correction_smooth α 1 small_pos identity_radius false).continuous
  have hk := neg_pos.mpr (PV.coefficient_neg ha hu)
  refine integral_pos_of_integrable_nonneg_ne_zero (x := ((0,1) : Point))
    (hc.mul ((signedDensity_smooth hp).continuous.comp continuous_snd)) hi ?_ ?_
  · intro z
    exact (mul_nonneg (mul_nonneg hk.le (Real.rpow_nonneg (radius_nonneg _) _))
      (density_signed hp he _)).trans_eq (heq z).symm
  · have hp₁ : φ 1 ≠ 0 := (hp.active _).mpr (by simpa using he')
    have hpos : 0 < signedDensity φ 1 := by
      rw [signedDensity,hp.left_zero he (by norm_num : (-1:ℝ) ≤ 0),zero_pow (by decide : 2 ≠ 0),sub_zero]
      exact sq_pos_of_ne_zero hp₁
    have hr : 0 < radius (0,1) := by norm_num [radius,sqLen]
    rw [heq]
    exact (mul_pos (mul_pos hk (Real.rpow_pos_of_pos hr _)) (mul_pos one_pos hpos)).ne'

end GsqgSingular.OldField
end
