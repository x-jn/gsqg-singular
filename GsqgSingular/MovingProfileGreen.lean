/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.EarlyKernelPV
public import GsqgSingular.FirstProfileHarmonic
public import GsqgSingular.OldFieldGraph

@[expose] public section

/-!
# The differentiated compact Green convolution

We compute both matrix coefficients with the true mask. For the wave
coefficient both horizontal derivatives act on the input harmonic.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open PV EarlyKernel
open PV.Convolution (green component action)
open OldField (strip)
open FirstProfile (harmonic Dx Dy dx_smul)
open GraphKernel (phase firstWave)
open GraphLevel (signedDensity)

variable {α d A e : ℝ} {φ p : ℝ → ℝ} {u : ℝ → ℂ} {f : Field}

theorem Kd_first (ha : 1 < α) (hu : α < 2) (hd : 0 < d) (hf : ContDiff ℝ 1 f) (x : Point) :
    (Kd α d f x).1 = ∫ z, (outer d * green α) z * (-Dy f (x-z)) := by
  obtain ⟨hi,h⟩ := Kd_potential ha hu hd hf x
  rw [h]
  exact fst_integral hi

theorem Kd_second (ha : 1 < α) (hu : α < 2) (hd : 0 < d) (hf : ContDiff ℝ 1 f) (x : Point) :
    (Kd α d f x).2 = ∫ z, (outer d * green α) z * Dx f (x-z) := by
  obtain ⟨hi,h⟩ := Kd_potential ha hu hd hf x
  rw [h]
  exact snd_integral hi

theorem coefficient_formula (ha : 1 < α) (hu : α < 2) (hd : 0 < d)
    (hf : ContDiff ℝ 2 f) (x : Point) :
    (fderiv ℝ (Kd α d f) x (1,0)).2 =
      ∫ z, (outer d * green α) z * Dx (Dx f) (x-z) := by
  have hc : ContDiff ℝ (1:ℕ) (Kd α d f) := Kd_regular ha hu hd (n := 1) hf
  have h := (kd_local ha hu hd true).action_step hf false
  have he (g : Field) : GlobalEnergy.step 1 false g = Dx g := by
    funext z
    rw [GlobalEnergy.step,one_smul]
    rfl
  rw [he,he] at h
  have h₁ : ContDiff ℝ 1 (Dx f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hh := ((hc.differentiable (by simp) x).hasFDerivAt.snd).fderiv
  rw [← Kd_second ha hu hd h₁]
  change (ContinuousLinearMap.snd ℝ ℝ ℝ ∘L fderiv ℝ (Kd α d f) x) (1,0) = _
  rw [← hh]
  exact congrFun h x

theorem strip_smooth (hp : Band.Bump e φ) : ContDiff ℝ ∞ (strip φ) :=
  hp.b_smooth.comp contDiff_snd

theorem strip_dx (hp : Band.Bump e φ) (z : Point) : Dx (strip φ) z = 0 := by
  have h := ((hp.b_deriv z.2).hasFDerivAt.comp z hasFDerivAt_snd).fderiv
  rw [Dx,show strip φ = Band.b φ ∘ Prod.snd from rfl,h]
  simp

theorem strip_dy (hp : Band.Bump e φ) (z : Point) : -Dy (strip φ) z = signedDensity φ z.2 := by
  have h := ((hp.b_deriv z.2).hasFDerivAt.comp z hasFDerivAt_snd).fderiv
  rw [Dy,show strip φ = Band.b φ ∘ Prod.snd from rfl,h]
  simp [signedDensity]

theorem strip_vertical (ha : 1 < α) (hu : α < 2) (hd : 0 < d) (hp : Band.Bump e φ)
    (x : Point) : (Kd α d (strip φ) x).2 = 0 := by
  rw [Kd_second ha hu hd ((strip_smooth hp).of_le (by simp))]
  simp only [strip_dx hp,mul_zero,integral_zero]

theorem strip_horizontal (ha : 1 < α) (hu : α < 2) (hd : 0 < d) (hp : Band.Bump e φ)
    (x : Point) :
    (Kd α d (strip φ) x).1 = ∫ z, (outer d * green α) z * signedDensity φ (x.2-z.2) := by
  rw [Kd_first ha hu hd ((strip_smooth hp).of_le (by simp))]
  simp only [strip_dy hp,Prod.snd_sub]

theorem harmonic_smooth (hp : ContDiff ℝ ∞ p) (hu : ContDiff ℝ ∞ u) (k : ℝ) :
    ContDiff ℝ ∞ (harmonic k p u) :=
  (hp.comp contDiff_snd).mul (contDiff_const.mul
    (Complex.reCLM.contDiff.comp ((Synthesis.character_smooth.comp
      (contDiff_const.mul contDiff_fst)).mul (hu.comp contDiff_snd))))

theorem harmonic_dx (hp : ContDiff ℝ ∞ p) (hu : ContDiff ℝ ∞ u) (k : ℝ) :
    Dx (harmonic k p u) = k • harmonic k p (fun y => Complex.I * u y) := by
  funext z
  let q := fun t : ℝ => (t,z.2)
  have hq : HasDerivAt q ((1,0) : Point) z.1 :=
    (hasDerivAt_id' z.1).prodMk (hasDerivAt_const _ z.2)
  have h₁ := ((harmonic_smooth hp hu k).differentiable (by simp) (q z.1)).hasFDerivAt.comp_hasDerivAt
    z.1 hq
  have h₂ : HasDerivAt (fun t : ℝ => k * t) k z.1 := hasDerivAt_const_mul k
  have h₃ := (Synthesis.character_deriv _).scomp z.1 h₂
  have h₄ := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt z.1 (h₃.mul_const (u z.2))).const_mul (-2)
  have h₅ := h₄.const_mul (p z.2)
  refine (h₁.unique h₅).trans ?_
  change p z.2 * (-2 * ((k • (phase (k*z.1) * Complex.I)) * u z.2).re) =
    k * (p z.2 * (-2 * (phase (k*z.1) * (Complex.I * u z.2)).re))
  rw [smul_mul_assoc,mul_assoc,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem harmonic_dxx (hp : ContDiff ℝ ∞ p) (hu : ContDiff ℝ ∞ u) (k : ℝ) :
    Dx (Dx (harmonic k p u)) = (-k^2) • harmonic k p u := by
  rw [harmonic_dx hp hu,dx_smul,harmonic_dx hp ((contDiff_const (c := Complex.I)).mul hu)]
  funext z
  simp only [Pi.smul_apply,smul_eq_mul,harmonic,firstWave,
    ← mul_assoc Complex.I Complex.I,← sq Complex.I,Complex.I_sq,neg_one_mul,mul_neg,Complex.neg_re]
  ring

theorem harmonic_formula (ha : 1 < α) (hu : α < 2) (hd : 0 < d)
    (hp : ContDiff ℝ ∞ p) (hw : ContDiff ℝ ∞ u) (k : ℝ) (x : Point) :
    (fderiv ℝ (Kd α d (harmonic k p u)) x (1,0)).2 =
      -k^2 * ∫ z, (outer d * green α) z * harmonic k p u (x-z) := by
  rw [coefficient_formula ha hu hd ((harmonic_smooth hp hw k).of_le (by simp)),
    harmonic_dxx hp hw,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun z => mul_left_comm _ _ _)

end GsqgSingular.MovingProfile
end
