/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileCommutation
public import GsqgSingular.FirstProfileLift
public import GsqgSingular.GraphKernelWave
public import GsqgSingular.GraphLevelProfile

@[expose] public section

/-!
# The flat density and the physical leading harmonic
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set MeasureTheory GraphLevel
open GraphKernel (phase firstWave)
open scoped Real ContDiff

variable {P δ e f : ℝ} {I : Set ℝ} {p : ℝ → ℝ} {Z : Event → ℝ} {u : ℝ → ℂ}

def densityField (hP : 0 < P) (δ : ℝ) (p : ℝ → ℝ) : Field :=
  fun z => p (GraphLevel.center hP (δ⁻¹ * z.2))

theorem off_bands (A : Admissible e I p Z) {y : ℝ} (hy : 5/4 ≤ |y|) : p y = 0 := by
  by_contra hn
  have h : |y| ≤ 1+e := by
    rcases supported A hn with h | h
    · exact abs_le.mpr ⟨by linarith [show 1-e ≤ y from h.1],h.2⟩
    · exact abs_le.mpr ⟨by linarith [show -1-e ≤ y from h.1],
        by linarith [show y ≤ -1+e from h.2]⟩
  linarith [A.narrow]

theorem density_regular (hP : 0 < P) (hw : 5/2 < P) (hδ : 0 < δ) (hs : δ*P = 2*π)
    (A : Admissible e I p Z) (hp : ContDiff ℝ ∞ p) :
    SmoothPeriodic (densityField hP δ p) := by
  let w := fun z : Point => p z.2
  have h := periodize_smooth hP hw (w := w) (fun _ hy => off_bands A hy)
    (hp.comp contDiff_snd)
  exact ⟨h.comp (contDiff_id.const_smul δ⁻¹),
    scalar_periodic (f := periodize hP w) hδ hs (fun _ _ => rfl) (periodize_vertical hP _)⟩

theorem profile_eq_tail (p : ℝ → ℝ) : profile p id = tail p := by
  funext y
  change (∫ t, (Ioi y).indicator p t) = ∫ t in Ioi y, p t
  rw [integral_indicator measurableSet_Ioi]

theorem flat_dy (hP : 0 < P) (hw : 5/2 < P) (A : Admissible e I p Z)
    (hn : Normalized e p) (δ : ℝ) :
    Dy (flat hP δ p) = (-δ⁻¹) • densityField hP δ p := by
  let w := fun z : Point => tail p z.2
  have h₀ (z : Point) (hy : 5/4 ≤ |z.2|) : w z = 0 := by
    have h := (raw_shape (s := 0) (zero_admissible A) hn
      (fun _ _ _ => by norm_num) 1 0 z.2).2 (by linarith)
    rw [W_eq_profile] at h
    change profile p (fun y => y + (0:ℝ)) z.2 = _ at h
    simp only [add_zero] at h
    change tail p z.2 = _
    rw [← profile_eq_tail]
    exact h
  have he : flat hP δ p = fun z => periodize hP w (δ⁻¹ • z) := by
    funext z
    rw [flat,profile_eq_tail]
    rfl
  have hd (z : Point) : fderiv ℝ w z (0,1) = -p z.2 := by
    have h := (tail_deriv A.integrable A.density z.2).hasFDerivAt.comp z
      (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
    change fderiv ℝ (tail p ∘ Prod.snd) z (0,1) = _
    rw [h.fderiv]
    simp
  funext z
  rw [Dy,he,fderiv_comp_smul,periodize_derivative hP hw h₀]
  change δ⁻¹ * (fderiv ℝ w (wrap hP (δ⁻¹ • z)) (0,1)) =
    -δ⁻¹ * p (GraphLevel.center hP (δ⁻¹*z.2))
  rw [hd,mul_neg,neg_mul]
  rfl

theorem phase_period {N : ℕ} (hN : f*P = 2*π*N) (x : ℝ) :
    phase (f*(x+P)) = phase (f*x) := by
  unfold phase
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨N,?_⟩
  rw [mul_add,hN]
  push_cast
  ring

def harmonic (f : ℝ) (p : ℝ → ℝ) (u : ℝ → ℂ) : Field :=
  fun z => p z.2 * firstWave u (f*z.1,z.2)

theorem leading_regular (hP : 0 < P) (hw : 5/2 < P) (hδ : 0 < δ) (hs : δ*P = 2*π)
    (A : Admissible e I p Z) (hp : ContDiff ℝ ∞ p) (hu : ContDiff ℝ ∞ u)
    {N : ℕ} (hN : f*P = 2*π*N) : SmoothPeriodic (leading hP f δ p (firstWave u)) := by
  have h : ContDiff ℝ ∞ (harmonic f p u) :=
    (hp.comp contDiff_snd).mul (contDiff_const.mul
      (Complex.reCLM.contDiff.comp ((Synthesis.character_smooth.comp
        (contDiff_const.mul contDiff_fst)).mul (hu.comp contDiff_snd))))
  have h₀ (z : Point) (hy : 5/4 ≤ |z.2|) : harmonic f p u z = 0 := by
    simp [harmonic,off_bands A hy]
  have hx (y : ℝ) : Function.Periodic (fun x => periodize hP (harmonic f p u) (x,y)) P := by
    intro x
    simp only [periodize,Function.comp_apply,wrap,harmonic,firstWave,phase_period hN]
  exact ⟨(periodize_smooth hP hw h₀ h).comp (contDiff_id.const_smul δ⁻¹),
    scalar_periodic hδ hs hx (periodize_vertical hP _)⟩

theorem dx_leading (hP : 0 < P) (f δ : ℝ) (p : ℝ → ℝ) (u : ℝ → ℂ)
    (hg : SmoothPeriodic (leading hP f δ p (firstWave u))) :
    Dx (leading hP f δ p (firstWave u)) =
      (f/δ) • leading hP f δ p (firstWave (fun y => Complex.I * u y)) := by
  funext z
  let Y := GraphLevel.center hP (δ⁻¹ * z.2)
  let q := fun t : ℝ => (t,z.2)
  have hq : HasDerivAt q ((1,0) : Point) z.1 :=
    (hasDerivAt_id' z.1).prodMk (hasDerivAt_const _ z.2)
  have h₁ := ((hg.1.differentiable (by simp) (q z.1)).hasFDerivAt).comp_hasDerivAt z.1 hq
  have h₂ : HasDerivAt (fun t : ℝ => f * (δ⁻¹ * t)) (f/δ) z.1 := by
    rw [div_eq_mul_inv]
    exact (hasDerivAt_const_mul δ⁻¹).const_mul f
  have h₃ := (Synthesis.character_deriv _).scomp z.1 h₂
  have h₄ := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt z.1 (h₃.mul_const (u Y))).const_mul (-2)
  have h₅ := h₄.const_mul (p Y)
  refine (h₁.unique h₅).trans ?_
  change p Y * (-2 * (((f/δ) • (phase (f * (δ⁻¹ * z.1)) * Complex.I)) * u Y).re) =
    f/δ * (p Y * (-2 * (phase (f * (δ⁻¹ * z.1)) * (Complex.I * u Y)).re))
  rw [smul_mul_assoc,mul_assoc,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem dxx_leading (hP : 0 < P) (hw : 5/2 < P) (hδ : 0 < δ) (hs : δ*P = 2*π)
    (A : Admissible e I p Z) (hp : ContDiff ℝ ∞ p) (hu : ContDiff ℝ ∞ u)
    {N : ℕ} (hN : f*P = 2*π*N) :
    Dx (Dx (leading hP f δ p (firstWave u))) =
      (-(f/δ)^2) • leading hP f δ p (firstWave u) := by
  have hg := leading_regular hP hw hδ hs A hp hu hN
  have hg' := leading_regular hP hw hδ hs A hp
    ((contDiff_const (c := Complex.I)).mul hu) hN
  rw [dx_leading hP f δ p u hg,dx_smul,dx_leading hP f δ p _ hg']
  funext z
  simp only [Pi.smul_apply,smul_eq_mul,leading,firstWave,
    ← mul_assoc Complex.I Complex.I,← sq Complex.I,Complex.I_sq,neg_one_mul,mul_neg,Complex.neg_re]
  ring

end GsqgSingular.FirstProfile
