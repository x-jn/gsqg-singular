/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileHarmonic
public import GsqgSingular.RieszMode
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Static shears as one-dimensional periodic Green modes

The period error is retained at the actual frequency. Its smallness at
order zero is used only for the linear wave. The flat shear uses its
first vertical derivative.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set MeasureTheory GraphLevel FirstScale
open GraphKernel (phase firstWave)
open scoped Real ContDiff

variable {P δ e f α Y : ℝ} {I : Set ℝ} {p : ℝ → ℝ} {Z : Event → ℝ} {u : ℝ → ℂ}

theorem band_distance {y : ℝ} (he : e ≤ 1/10) (hy : y ∈ bands e) :
    9/10 ≤ |y| ∧ |y| ≤ 11/10 := by
  rcases hy with h | h
  · obtain ⟨a,b⟩ := show 1-e ≤ y ∧ y ≤ 1+e from h
    rw [abs_of_nonneg (by linarith : 0 ≤ y)]
    constructor <;> linarith
  · obtain ⟨a,b⟩ := show -1-e ≤ y ∧ y ≤ -1+e from h
    rw [abs_of_nonpos (by linarith : y ≤ 0)]
    constructor <;> linarith

theorem vertical_range (hδ : 0 < δ) (hd : δ ≤ 1) (he : e ≤ 1/10)
    (hY : |Y| ≤ 1/4) {y : ℝ} (hy : y ∈ bands e) :
    |δ*(Y-y)| < π ∧ Y-y ≠ 0 := by
  obtain ⟨hl,hu⟩ := band_distance he hy
  refine ⟨?_,fun h => ?_⟩
  · rw [abs_mul,abs_of_pos hδ]
    exact (mul_le_of_le_one_left (abs_nonneg _) hd).trans_lt ((abs_sub _ _).trans_lt
      (by linarith [Real.pi_gt_three]))
  · rw [sub_eq_zero.mp h] at hY
    linarith

theorem phase_wave (f r : ℝ) : phase (f*(-r)) = Riesz.wave f r := by
  unfold phase Riesz.wave
  congr 1
  push_cast
  ring

theorem mode_real (ha : 1 < α) (hu : α < 2) (hδ : 0 < δ) (hs : δ*P = 2*π)
    {v : ℝ} (hv : |δ*v| < π) (hne : v ≠ 0) (f : ℝ) (a : ℂ) (c : ℝ) :
    (∫ r in periodInterval P,
      periodicKernel α δ r v * (c * (phase (f*(-r)) * a).re)) =
      c * (Riesz.periodicMode α P δ f v * a).re := by
  have hi := Riesz.periodicMode_integrable ha hu hδ hs f hv hne
  have hm := hi.mul_const a
  have hre : (∫ x in Icc (-(P/2)) (P/2), Riesz.periodicIntegrand α δ f v x * a).re =
      ∫ x in Icc (-(P/2)) (P/2), (Riesz.periodicIntegrand α δ f v x * a).re := (integral_re hm).symm
  rw [Riesz.periodicMode,← integral_mul_const,hre,← integral_const_mul,periodInterval]
  refine setIntegral_congr_fun measurableSet_Icc (fun r _ => ?_)
  rw [phase_wave]
  simp only [periodicKernel,scaledKernel,Riesz.periodicIntegrand,Prod.smul_mk,smul_eq_mul,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

def modeDensity (α P δ f : ℝ) (p : ℝ → ℝ) (u : ℝ → ℂ) (Y y : ℝ) :=
  p y * (Riesz.periodicMode α P δ f (Y-y) * u y).re

/-- The vertical density is integrable, including at horizontal frequency
zero. Points with y = Y contribute zero by the support restriction. -/
theorem mode_potential (ha : 1 < α) (hu : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hs : δ*P = 2*π) (hw : 5/2 < P) (A : Admissible e I p Z)
    (hY : |Y| ≤ 1/4) {c : ℝ} {w : Field}
    (hy : ∀ x, Function.Periodic (fun y => w (x,y)) P)
    (hc : Continuous w) (hr : SmoothPeriodic (fun x => w (δ⁻¹ • x)))
    (he : ∀ y ∈ periodInterval P, ∀ r : ℝ,
      w (-r,y) = c * p y * (phase (f*(-r)) * u y).re) :
    Integrable (fun y => c * modeDensity α P δ f p u Y y) ∧
    (δ^2)⁻¹ * Synthesis.potential α (δ^α • (fun x => w (δ⁻¹ • x))) (0,δ*Y) =
      c * ∫ y, modeDensity α P δ f p u Y y := by
  let q : Point := (0,Y)
  let J := cellIntegrand (periodicKernel α δ) w q
  have hG := torus_kernel ha hu
  have hi : IntegrableOn J (periodCell P) := cell_integrable hG (δ^α) hδ hc P q
  have hh : Integrable J ((volume.restrict (periodInterval P)).prod
      (volume.restrict (periodInterval P))) := by
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact hi
  let d := fun y => c * modeDensity α P δ f p u Y y
  have heq : (fun y => ∫ r in periodInterval P, J (r,y)) =ᵐ[volume.restrict (periodInterval P)] d := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (periodInterval P) from measurableSet_Icc)]
      with y hy'
    have h : (fun r => J (r,y)) = fun r =>
        periodicKernel α δ r (Y-y) * (c * p y * (phase (f*(-r)) * u y).re) := by
      funext r
      simp only [J,cellIntegrand,q,zero_sub,he y hy']
    change (∫ r in periodInterval P, J (r,y)) = d y
    rw [h]
    by_cases hp : p y = 0
    · simp [d,modeDensity,hp]
    obtain ⟨hv,hn⟩ := vertical_range hδ hd A.narrow hY (supported A hp)
    rw [mode_real ha hu hδ hs hv hn]
    exact mul_assoc _ _ _
  have hz (y) (hy : y ∉ periodInterval P) : d y = 0 := by
    have hp : p y = 0 := by
      by_contra h
      exact hy (abs_le.mp ((band_distance A.narrow (supported A h)).2.trans (by linarith)))
    simp [d,modeDensity,hp]
  have hdt : IntegrableOn d (periodInterval P) := hh.integral_prod_right.congr heq
  have hdh : Integrable d := (integrableOn_iff_integrable_of_support_subset
    (show Function.support d ⊆ periodInterval P from
      fun y h => of_not_not fun h' => h (hz y h'))).mp hdt
  refine ⟨hdh,?_⟩
  have hi' : δ⁻¹ • ((0,δ*Y) : Point) = q := by
    ext <;> simp [q,hδ.ne']
  have hp := hG.physical_potential (w := w) (a := δ^α) hδ (by linarith : 0 < P) hs hy hc
    (GlobalEnergy.smul_reg hr (δ^α)) (0,δ*Y) (by rw [hi']; exact hi)
  rw [hi'] at hp
  change (δ^2)⁻¹ * Synthesis.potential α (physical (δ^α) δ w) (0,δ*Y) = _
  rw [hp,inv_mul_cancel_left₀ (by positivity),← integral_const_mul]
  change (∫ z in periodCell P, J z) = ∫ y, d y
  rw [periodCell,Measure.volume_eq_prod,← Measure.prod_restrict,integral_prod_symm _ hh,
    integral_congr_ae heq,setIntegral_eq_integral_of_forall_compl_eq_zero hz]

theorem scaled_cont {w : Field} (hδ : 0 < δ) (hr : SmoothPeriodic (fun x => w (δ⁻¹ • x))) :
    Continuous w := by
  have h := hr.1.continuous.comp (continuous_id.const_smul δ)
  simpa only [Function.comp_def,Pi.smul_apply,id_eq,inv_smul_smul₀ hδ.ne'] using h

theorem waveShear_formula (ha : 1 < α) (hu : α < 2) (hP : 0 < P) (hw : 5/2 < P)
    (hδ : 0 < δ) (hd : δ ≤ 1) (hs : δ*P = 2*π)
    (A : Admissible e I p Z) (hp : ContDiff ℝ ∞ p) (hf : ContDiff ℝ ∞ u)
    {N : ℕ} (hN : f*P = 2*π*N) :
    Integrable (modeDensity α P δ f p u 0) ∧
      waveShear α δ (leading hP f δ p (firstWave u)) =
        2*f^2 * ∫ y, modeDensity α P δ f p u 0 y := by
  let w := periodize hP (harmonic f p u)
  have hr := leading_regular hP hw hδ hs A hp hf hN
  have h₀ (z : Point) (hy : 5/4 ≤ |z.2|) : harmonic f p u z = 0 := by
    simp [harmonic,off_bands A hy]
  have he (y) (hy : y ∈ periodInterval P) (r : ℝ) :
      w (-r,y) = -2 * p y * (phase (f*(-r)) * u y).re := by
    have h : |((-r,y) : Point).2| < P - 5/4 := (abs_le.mpr hy).trans_lt (by linarith)
    unfold w
    rw [periodize_chart hP hw h₀ h,harmonic,firstWave]
    ring
  obtain ⟨h₁,h₂⟩ := mode_potential ha hu hδ hd hs hw A (Y := 0) (by norm_num)
    (periodize_vertical hP _) (scaled_cont (w := w) hδ hr) hr he
  constructor
  · simpa only [inv_mul_cancel_left₀ (by norm_num : (-2:ℝ) ≠ 0)] using
      h₁.const_mul ((-2:ℝ)⁻¹)
  · rw [waveShear_potential hu.le hr (dxx_leading hP hw hδ hs A hp hf hN)]
    rw [mul_zero] at h₂
    change (δ^2)⁻¹ * Synthesis.potential α (δ^α • leading hP f δ p (firstWave u)) 0 = _ at h₂
    rw [div_pow,div_eq_mul_inv]
    linear_combination -f^2 * h₂

theorem baseShear_formula (ha : 1 < α) (hu : α < 2) (hP : 0 < P) (hw : 5/2 < P)
    (hδ : 0 < δ) (hd : δ ≤ 1) (hs : δ*P = 2*π)
    (A : Admissible e I p Z) (hp : ContDiff ℝ ∞ p) (hn : Normalized e p)
    (hg : SmoothPeriodic (flat hP δ p)) :
    (∀ Y : ℝ, |Y| ≤ 1/4 → Integrable (modeDensity α P δ 0 p (fun _ => 1) Y)) ∧
    HasDerivAt (fun Y => ∫ y, modeDensity α P δ 0 p (fun _ => 1) Y y)
      (baseShear α δ (flat hP δ p)) 0 := by
  let w := periodize hP (fun z : Point => p z.2)
  have hr := density_regular hP hw hδ hs A hp
  have he (y) (hy : y ∈ periodInterval P) (r : ℝ) :
      w (-r,y) = 1 * p y * (phase (0*(-r)) * (1:ℂ)).re := by
    have h : |((-r,y) : Point).2| < P - 5/4 := (abs_le.mpr hy).trans_lt (by linarith)
    unfold w
    rw [periodize_chart hP hw (w := fun z : Point => p z.2) (fun _ hy => off_bands A hy) h]
    simp [phase]
  have H (Y : ℝ) (hy : |Y| ≤ 1/4) :=
    mode_potential (u := fun _ => 1) ha hu hδ hd hs hw A hy (periodize_vertical hP _)
      (scaled_cont (w := w) hδ hr) hr he
  refine ⟨fun Y h => by simpa only [one_mul] using (H Y h).1,?_⟩
  refine (baseShear_deriv hu.le hδ hg hr (flat_dy hP hw A hn δ)).congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ) < 1/4)] with Y hy
  rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hy
  have h := (H Y hy.le).2.symm
  rw [one_mul] at h
  exact h

end GsqgSingular.FirstProfile
