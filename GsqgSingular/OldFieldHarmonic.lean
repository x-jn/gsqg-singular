/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldGraph
public import GsqgSingular.OldFieldPlane
public import GsqgSingular.FirstProfileHarmonic
public import GsqgSingular.BandSmoothDefs

@[expose] public section

/-!
# Real amplitudes of the smooth frozen eigenfunction

The eigenfunction need only have its vertical symmetry on the two
active bands. Multiplication by the signed density gives the full
evenness of the scalar harmonic on the plane.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology Real
namespace GsqgSingular.OldField
open GraphLevel FirstProfile
open GraphKernel (firstWave phase)

variable {e f α μ B P δ : ℝ} {p φ : ℝ → ℝ} {I : Set ℝ} {Z : Event → ℝ} {u : ℝ → ℂ}

def waveCos (u : ℝ → ℂ) (y : ℝ) := -2 * (u y).re
def waveSin (u : ℝ → ℂ) (y : ℝ) := 2 * (u y).im

theorem first_mode (f : ℝ) (u : ℝ → ℂ) (z : Point) :
    firstWave u (f*z.1,z.2) = mode f (waveCos u) (waveSin u) z := by
  simp only [mode,firstWave,phase,Complex.mul_re,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,waveCos,waveSin]
  ring

theorem harmonic_mode_eq (f : ℝ) (p : ℝ → ℝ) (u : ℝ → ℂ) :
    harmonic f p u = mode f (p*waveCos u) (p*waveSin u) := by
  funext z
  rw [mode_weighted,harmonic,first_mode]

theorem wave_size (u : ℝ → ℂ) (y : ℝ) :
    |waveCos u y| + |waveSin u y| ≤ 4 * ‖u y‖ := by
  rw [waveCos,waveSin,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [Complex.abs_re_le_norm (u y),Complex.abs_im_le_norm (u y)]

theorem wave_diff (u : ℝ → ℂ) (y z : ℝ) :
    |waveCos u y-waveCos u z| + |waveSin u y-waveSin u z| ≤ 4 * ‖u y-u z‖ := by
  simpa only [waveCos,waveSin,Complex.sub_re,Complex.sub_im,mul_sub] using
    wave_size (fun t => u t - u z) y

theorem eigen_amplitude (A : Admissible e I p Z)
    (h : Band.SmoothWave e φ (α-1) f μ u) {y : ℝ} (hy : p y ≠ 0) :
    |waveCos u y| + |waveSin u y| ≤ 4 := by
  have hy' : y ∈ Horizontal.VerticalJet.domain e := (supported A hy).elim Or.inr Or.inl
  exact (wave_size u y).trans (mul_le_of_le_one_right (by norm_num) (h.upper y hy'))

theorem eigen_harmonic (A : Admissible e I p Z)
    (h : Band.SmoothWave e φ (α-1) f μ u) (hp : ∀ y, |p y| ≤ B) :
    Harmonic (B*4) f (harmonic f p u) := by
  have hu : Measurable u := h.smooth.continuous.measurable
  rw [harmonic_mode_eq]
  refine harmonic_mode ?_ ?_ (fun y => ?_) (fun y => ?_) (fun y => ?_) f
  · exact A.density.measurable.mul (measurable_const.mul (Complex.continuous_re.measurable.comp hu))
  · exact A.density.measurable.mul (measurable_const.mul (Complex.continuous_im.measurable.comp hu))
  · by_cases hy : p y = 0
    · simp [A.odd,hy]
    have hy' : y ∈ Horizontal.VerticalJet.domain e := (supported A hy).elim Or.inr Or.inl
    simp [A.odd,waveCos,h.symmetry y hy']
  · by_cases hy : p y = 0
    · simp [A.odd,hy]
    have hy' : y ∈ Horizontal.VerticalJet.domain e := (supported A hy).elim Or.inr Or.inl
    simp [A.odd,waveSin,h.symmetry y hy']
  · rw [Pi.mul_apply,Pi.mul_apply,abs_mul,abs_mul,← mul_add]
    have hB := (abs_nonneg _).trans (hp y)
    by_cases hy : p y = 0
    · rw [hy,abs_zero,zero_mul]
      positivity
    exact mul_le_mul (hp y) (eigen_amplitude A h hy) (by positivity) hB

theorem eigen_flat (A : Admissible e I p Z) (f : ℝ) (u : ℝ → ℂ) :
    Flat (harmonic f p u) 0 := by
  have hz (y : ℝ) (hy : |y| ≤ 1/4) : p y = 0 := by
    by_contra hn
    have he := A.narrow
    rcases supported A hn with h|h
    · linarith only [he,show 1-e ≤ y from h.1,(abs_le.mp hy).2]
    · linarith only [he,show y ≤ -1+e from h.2,(abs_le.mp hy).1]
  intro z h
  rw [sub_zero] at h
  have hy := (norm_snd_le z).trans ((PV.norm_le_radius z).trans h)
  rw [Real.norm_eq_abs] at hy
  simp [harmonic,hz _ hy,hz 0 (by norm_num)]

theorem leading_match (hP : 0 < P) (hδ : 0 < δ) (f : ℝ) (p : ℝ → ℝ) (u : ℝ → ℂ)
    (z : Point) (hz : ‖z‖ ≤ P/4) :
    leading hP f δ p (firstWave u) (δ • z) = harmonic f p u z := by
  have he : GraphLevel.center hP z.2 = z.2 := by
    by_contra hn
    have h := (GraphLevel.center_gap hP hn).trans (abs_sub _ _)
    have hy := (norm_snd_le z).trans hz
    rw [Real.norm_eq_abs] at hy
    linarith only [hP,h,hy,GraphLevel.abs_center hP z.2]
  simp only [leading,harmonic,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    inv_mul_cancel_left₀ hδ.ne',he]

theorem leading_bound (hP : 0 < P) (δ : ℝ)
    (h : Uniform B (harmonic f p u)) (z : Point) :
    |leading hP f δ p (firstWave u) z| ≤ B :=
  h.bound (δ⁻¹*z.1,GraphLevel.center hP (δ⁻¹*z.2))

end GsqgSingular.OldField
end
