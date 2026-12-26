/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileWaveSign
public import GsqgSingular.GraphKernelLinear
public import GsqgSingular.BandCenter

@[expose] public section

/-!
# The flat shear retains the exact frozen coefficient

We take the difference of the actual and planar zero modes before
differentiating. The periodic error then costs δ^α instead of δ^(α-1).
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set MeasureTheory GraphLevel Filter
open scoped Real ContDiff Topology

variable {P δ α e R : ℝ} {I : Set ℝ} {φ : ℝ → ℝ} {Z : Event → ℝ}

def baseError (α δ : ℝ) := δ^α * (Riesz.modeConstant α * 3)

def errDensity (α δ : ℝ) (φ : ℝ → ℝ) (Y y : ℝ) :=
  signedDensity φ y * (Riesz.modeError α δ 0 (Y-y)).re

theorem base_difference (ha : 1 < α) (hu : α < 2)
    (hδ : 0 < δ) (hd : δ ≤ 1) (hs : δ*P = 2*π)
    (he : e ≤ 1/10) (h : Band.Bump e φ) {Y : ℝ} (hY : |Y| ≤ 1/4)
    (hi : Integrable (modeDensity α P δ 0 (signedDensity φ) (fun _ => 1) Y)) :
    Integrable (errDensity α δ φ Y) ∧
    (∫ y, modeDensity α P δ 0 (signedDensity φ) (fun _ => 1) Y y) -
      Band.U (Band.density φ) (α-1) Y = ∫ y, errDensity α δ φ Y y := by
  let u := fun t => (signedDensity φ t : ℂ)
  obtain ⟨Q,hQ⟩ := GraphKernel.signed_profile h
  have hw (t) (ht : t ∈ Horizontal.VerticalJet.domain e) : |Y-t| ≤ 3 := by
    have hh := (band_distance he (show t ∈ bands e from ht.elim Or.inr Or.inl)).2
    exact (abs_sub _ _).trans (by linarith)
  have hm := (GraphKernel.source_transform (y := Y) ha hu 0 hQ.continuous.measurable
    hQ.bound (fun t ht => hw t (Classical.byContradiction fun hn => ht (hQ.support t hn)))).1
  have hh : (∫ y, (GraphKernel.blockDensity α 0 Y u y).re) = Band.U (Band.density φ) (α-1) Y := by
    have hi : (∫ y, (GraphKernel.blockDensity α 0 Y u y).re) =
        (GraphKernel.blockIntegral α 0 Y u).re := integral_re hm
    rw [hi, GraphKernel.shear_identity ha hu h hw,Complex.ofReal_re]
  have heq : errDensity α δ φ Y =
      fun y => modeDensity α P δ 0 (signedDensity φ) (fun _ => 1) Y y -
        (GraphKernel.blockDensity α 0 Y u y).re := by
    funext y
    by_cases hy : y ∈ Horizontal.VerticalJet.domain e
    · obtain ⟨hv,hne⟩ := vertical_range hδ hd he hY
        (show y ∈ bands e from hy.elim Or.inr Or.inl)
      simp only [modeDensity,errDensity,Riesz.periodicMode_eq ha hu hδ hs 0 hv hne,
        mul_one,Complex.add_re,Complex.ofReal_re,GraphKernel.blockDensity,u,
        Complex.re_ofReal_mul]
      ring
    · simp [modeDensity,errDensity,GraphKernel.blockDensity,u,GraphKernel.signed_support h hy]
  rw [heq,← hh]
  exact ⟨hi.sub hm.re,(integral_sub hi hm.re).symm⟩

theorem err_lipschitz (ha : 1 < α) (hu : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (A : Admissible e I (signedDensity φ) Z)
    {Y : ℝ} (hY : Y ∈ Icc 0 (1/4)) (y : ℝ) :
    ‖errDensity α δ φ Y y - errDensity α δ φ 0 y‖ ≤
      |signedDensity φ y| * (baseError α δ * Y) := by
  by_cases hy : y ∈ bands e
  case neg => simp [errDensity,A.support_bands hy]
  have hm (r : ℝ) (hr : r ∈ Icc (0:ℝ) Y) : |δ*(r-y)| < π :=
    (vertical_range hδ hd A.narrow (Y := r) (by
      rw [abs_of_nonneg hr.1]
      exact hr.2.trans hY.2) hy).1
  have hder (r : ℝ) (hr : r ∈ Icc (0:ℝ) Y) :
      HasDerivWithinAt (fun z => Riesz.modeError α δ 0 (z-y))
        (iteratedDeriv 1 (Riesz.modeError α δ 0) (r-y)) (Icc 0 Y) r := by
    have h := Riesz.modeError_hasDerivAt ha hu hδ 0 (hm r hr) 0
    rw [iteratedDeriv_zero] at h
    simpa only [one_smul,Function.comp_def] using
      (h.scomp r ((hasDerivAt_id' r).sub_const y)).hasDerivWithinAt (s := Icc 0 Y)
  have hb (r : ℝ) (hr : r ∈ Icc (0:ℝ) Y) :
      ‖iteratedDeriv 1 (Riesz.modeError α δ 0) (r-y)‖ ≤ baseError α δ := by
    simpa [baseError] using Riesz.modeError_bound_delta ha hu hδ 0 (hm r hr) 1
  have h := (convex_Icc (0:ℝ) Y).norm_image_sub_le_of_norm_hasDerivWithin_le
    hder hb (left_mem_Icc.mpr hY.1) (right_mem_Icc.mpr hY.1)
  rw [sub_zero,Real.norm_of_nonneg hY.1] at h
  rw [errDensity,errDensity,← mul_sub,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,
    ← Complex.sub_re]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans h) (abs_nonneg _)

theorem baseShear_error (ha : 1 < α) (hu : α < 2) (hP : 0 < P) (hw : 5/2 < P)
    (hδ : 0 < δ) (hd : δ ≤ 1) (hs : δ*P = 2*π)
    (s : Band.Scales (α-1) R e) (h : Band.Bump e φ)
    (A : Admissible e I (signedDensity φ) Z)
    (hg : SmoothPeriodic (flat hP δ (signedDensity φ))) :
    |baseShear α δ (flat hP δ (signedDensity φ)) - Band.beta (Band.density φ) (α-1)| ≤
      2 * baseError α δ := by
  let _ : IsProbabilityMeasure (Band.density φ) := h.probability
  have hn := normalized h s.thin
  obtain ⟨hi,hb⟩ := baseShear_formula ha hu hP hw hδ hd hs A (signedDensity_smooth h) hn hg
  have hdiff (Y : ℝ) (hY : |Y| ≤ 1/4) :=
    base_difference ha hu hδ hd hs s.thin h hY (hi Y hY)
  have hbound := (hb.sub (Band.beta_integral s h.profile).2).tendsto_slope.mono_left
    (nhdsGT_le_nhdsNE 0)
  rw [← Real.norm_eq_abs]
  refine le_of_tendsto hbound.norm ?_
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/4)]
    with Y hy hY
  have hp : 0 < Y := hy
  obtain ⟨h₀,he₀⟩ := hdiff 0 (by norm_num)
  obtain ⟨h₁,he₁⟩ := hdiff Y (by rw [abs_of_pos hp]; exact hY.2.le)
  rw [slope_def_module,norm_smul,sub_zero, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
    inv_mul_le_iff₀ hp]
  simp only [Pi.sub_apply,he₁,he₀]
  rw [← integral_sub h₁ h₀]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono (h₁.sub h₀).norm
    (A.integrable.abs.mul_const (baseError α δ * Y))
      (err_lipschitz ha hu hδ hd A ⟨hp.le,hY.2.le⟩)).trans_eq ?_)
  rw [integral_mul_const,abs_mass A hn]
  ring

end GsqgSingular.FirstProfile
