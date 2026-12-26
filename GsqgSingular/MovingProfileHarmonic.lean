/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileBase
public import GsqgSingular.FirstProfileWaveSign
public import GsqgSingular.OldFieldHarmonic
public import GsqgSingular.OldFieldFrequency

@[expose] public section

/-!
# The compact and uncut lower-left coefficients

The spatial frequency k used for the velocity may differ from the
frequency f of the normalized mode. The estimates below only require
that k belongs to a fixed positive compact interval.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology ComplexConjugate
namespace GsqgSingular.MovingProfile

open PV MovingFrame Stretch EarlyKernel OldField
open PV.Convolution (green)
open GraphLevel (Admissible Normalized bands Event)
open FirstProfile (harmonic band_distance supported signed_amplitude pair_mass waveFloor
  plane_bounds plane_pos exponent)
open GraphKernel (source blockIntegral blockDensity firstWave)

variable {α d k f κ μ e y hi lo B : ℝ} {φ p : ℝ → ℝ} {u : ℝ → ℂ}
  {I : Set ℝ} {Z : Event → ℝ}

def weighted (p : ℝ → ℝ) (u : ℝ → ℂ) (y : ℝ) := (p y : ℂ) * u y

def compactWave (α d k : ℝ) (p : ℝ → ℝ) (u : ℝ → ℂ) :=
  (entries (center α d (harmonic k p u))).c

theorem harmonic_core (A : Admissible e I p Z) (k : ℝ) (u : ℝ → ℂ) :
    Core (harmonic k p u) := by
  have hz (t : ℝ) (ht : |t| ≤ 3/4) : p t = 0 := by
    by_contra hn
    linarith only [ht,(band_distance A.narrow (supported A hn)).1]
  intro z ht
  simp [harmonic,hz _ ht,hz 0 (by norm_num)]

theorem harmonic_thin (A : Admissible e I p Z) (k : ℝ) (u : ℝ → ℂ) :
    Thin (harmonic k p u) := by
  intro z hz
  simp [harmonic,FirstProfile.off_bands A (show 5/4 ≤ |z.2| by linarith)]

theorem harmonic_moving (A : Admissible e I p Z)
    (h : Band.SmoothWave e φ (α-1) f μ u) (hp : ∀ y, |p y| ≤ B) (k : ℝ) :
    Harmonic (B*4) k (harmonic k p u) := by
  have hu : Measurable u := h.smooth.continuous.measurable
  rw [harmonic_mode_eq]
  refine harmonic_mode ?_ ?_ (fun y => ?_) (fun y => ?_) (fun y => ?_) k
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

theorem weighted_measurable (A : Admissible e I p Z) (h : ContDiff ℝ ∞ u) :
    Measurable (weighted p u) :=
  (Complex.measurable_ofReal.comp A.density.measurable).mul h.continuous.measurable

theorem weighted_bound (A : Admissible e I p Z)
    (h : Band.SmoothWave e φ (α-1) f μ u) (hp : ∀ y, |p y| ≤ B) (y : ℝ) :
    ‖weighted p u y‖ ≤ B := by
  by_cases hy : p y = 0
  · simpa [weighted,hy] using (abs_nonneg _).trans (hp y)
  have hy' : y ∈ Horizontal.VerticalJet.domain e := (supported A hy).elim Or.inr Or.inl
  rw [weighted,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (h.upper y hy')).trans (hp y)

theorem weighted_margin (A : Admissible e I p Z) (u : ℝ → ℂ) (y : ℝ)
    (hy : weighted p u y ≠ 0) : |0-y| ≤ 3 := by
  have hx : p y ≠ 0 := fun h => hy (by simp [weighted,h])
  rw [zero_sub,abs_neg]
  exact (band_distance A.narrow (supported A hx)).2.trans (by norm_num)

theorem compact_formula (ha : 1 < α) (hu : α < 2) (hd : 0 < d)
    (A : Admissible e I p Z) (hp : ContDiff ℝ ∞ p) (hw : ContDiff ℝ ∞ u) (k : ℝ) :
    compactWave α d k p u = 2*k^2 * block α d k 0 (weighted p u) := by
  change (fderiv ℝ (Kd α d (harmonic k p u)) 0 (1,0)).2 = _
  rw [harmonic_formula ha hu hd hp hw,block]
  let F := fun z : Point => (outer d * green α) z * harmonic k p u (0-z)
  have hs (z : Point) (hz : 3 < |z.2|) : F z = 0 := by
    have h := harmonic_thin A k u (0-z) (by simpa using hz)
    simp only [F,h,mul_zero]
  rw [slab_integral hs,← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [F,harmonic,source,firstWave,weighted,Pi.mul_apply,zero_sub,Prod.fst_neg,
    Prod.snd_neg,FirstProfile.phase_wave,
    GraphLevel.Principal.green_eq_potential ha hu,Riesz.G,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem uncut_formula (ha : 1 < α) (hu : α < 2) (A : Admissible e I p Z)
    (hp : ContDiff ℝ ∞ p) (h : Band.SmoothWave e φ (α-1) f μ u)
    (hb : ∀ y, |p y| ≤ B) (k : ℝ) :
    β₁ α (harmonic k p u) = 2*k^2 * (blockIntegral α k 0 (weighted p u)).re := by
  obtain ⟨C,hC,h'⟩ := center_asymptotic ha hu
  have hv := (harmonic_moving A h hb k).toUniform
  have h₁ : Tendsto (fun d : ℝ => compactWave α d k p u) atTop (𝓝 (β₁ α (harmonic k p u))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht : Tendsto (fun d : ℝ => C*(B*4)*d^(-1-α)) atTop (𝓝 0) := by
      simpa only [neg_add,← sub_eq_add_neg,mul_zero] using
        (tendsto_rpow_neg_atTop (show 0 < 1+α by linarith)).const_mul (C*(B*4))
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
    filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
    rw [Real.norm_eq_abs]
    exact (EarlyStretch.box_of_norm (h' hd hv (harmonic_thin A k u) (harmonic_core A k u))).c
  have h₂ := (block_limit ha hu k (weighted_measurable A h.smooth)
    (weighted_bound A h hb) (weighted_margin A u)).const_mul (2*k^2)
  apply tendsto_nhds_unique h₁
  refine h₂.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
  exact (compact_formula ha hu hd A hp h.smooth k).symm

theorem weighted_real (A : Admissible e I p Z)
    (h : Band.SmoothWave e φ (α-1) f μ u) (k : ℝ) :
    (blockIntegral α k 0 (weighted p u)).im = 0 := by
  let F := blockDensity α k 0 (weighted p u)
  have he (y : ℝ) : F (-y) = conj (F y) := by
    by_cases hy : p y = 0
    · simp [F,blockDensity,weighted,A.odd,hy]
    have h' : y ∈ Horizontal.VerticalJet.domain e := (supported A hy).elim Or.inr Or.inl
    simp [F,blockDensity,weighted,A.odd,h.symmetry y h']
  have hh : (∫ y, F y) = conj (∫ y, F y) := by
    rw [← integral_conj,← integral_neg_eq_self F volume]
    simp_rw [he]
  have hx := congrArg Complex.im hh
  rw [Complex.conj_im] at hx
  change (∫ y, F y).im = 0
  linarith only [hx]

theorem real_block_bounds (ha : 1 < α) (hu : α < 2) (hk : 0 < k) (hh : k ≤ hi)
    (hκ : 0 < κ) (A : Admissible e I p Z) (hn : Normalized e p)
    (h : Band.SmoothWave e φ (α-1) f μ u) (hr : ∀ y ∈ Band.I e, κ ≤ (u y).re)
    (hb : ∀ y, |p y| ≤ B) :
    waveFloor α hi κ * 2 ≤ (blockIntegral α k 0 (weighted p u)).re ∧
    (blockIntegral α k 0 (weighted p u)).re ≤ Band.base (α-1) (9/10) * 2 := by
  have hI := (GraphKernel.source_transform ha hu k (weighted_measurable A h.smooth)
    (weighted_bound A h hb) (weighted_margin A u)).1
  have hRI : (∫ t, (blockDensity α k 0 (weighted p u) t).re) =
      (∫ t, blockDensity α k 0 (weighted p u) t).re := integral_re hI
  have hI' : Integrable (fun t => (blockDensity α k 0 (weighted p u) t).re) := hI.re
  rw [blockIntegral,← hRI]
  refine pair_mass A hn hI' ?_
  intro y
  by_cases hy : y ∈ bands e
  case neg => simp [blockDensity,weighted,A.support_bands hy]
  obtain ⟨h₁,h₂⟩ := band_distance A.narrow hy
  obtain ⟨h₃,h₄⟩ := plane_bounds (exponent ha hu) hk.le hh h₁ h₂
  obtain ⟨_,hl,hr'⟩ := signed_amplitude A hn h hr hy
  have hG := plane_pos (exponent ha hu) (hk.le.trans hh)
  have hm := mul_le_mul h₃ hl (mul_nonneg hκ.le (abs_nonneg _)) (hG.le.trans h₃)
  have hM := mul_le_mul h₄ hr' ((mul_nonneg hκ.le (abs_nonneg _)).trans hl)
    ((hG.le.trans h₃).trans h₄)
  simp only [blockDensity,weighted,zero_sub,abs_neg,abs_of_pos hk,Complex.re_ofReal_mul,
    waveFloor,mul_assoc]
  exact ⟨hm,hM⟩

theorem compact_bounds (ha : 1 < α) (hu : α < 2) (hd : 0 < d)
    (hl : 0 < lo) (hk : k ∈ Icc lo hi) (hκ : 0 < κ)
    (A : Admissible e I p Z) (hn : Normalized e p) (hp : ContDiff ℝ ∞ p)
    (h : Band.SmoothWave e φ (α-1) f μ u) (hr : ∀ y ∈ Band.I e, κ ≤ (u y).re)
    (hb : ∀ y, |p y| ≤ B)
    (he : blockK α*B*d^(1-α) ≤ min (waveFloor α hi κ) 1) :
    compactWave α d k p u ∈
      Icc (2*lo^2 * waveFloor α hi κ) (4*hi^2 * FirstProfile.waveCap α) := by
  have hk₀ := hl.trans_le hk.1
  have hF := FirstProfile.waveFloor_pos ha hu (hk₀.le.trans hk.2) hκ
  obtain ⟨h₁,h₂⟩ := real_block_bounds ha hu hk₀ hk.2 hκ A hn h hr hb
  obtain ⟨h₃,h₄⟩ := abs_le.mp (block_error ha hu hd k (weighted_measurable A h.smooth)
    (weighted_bound A h hb) (weighted_margin A u))
  have h₅ : waveFloor α hi κ ≤ block α d k 0 (weighted p u) := by
    linarith only [h₁,h₃,he.trans (min_le_left _ _)]
  have h₆ : block α d k 0 (weighted p u) ≤ FirstProfile.waveCap α * 2 := by
    unfold FirstProfile.waveCap
    linarith only [h₂,h₄,he.trans (min_le_right _ _)]
  rw [compact_formula ha hu hd A hp h.smooth]
  refine ⟨mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hk.1 2)
    zero_le_two) h₅ hF.le (by positivity),?_⟩
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk₀.le hk.2 2)
    zero_le_two) h₆ (hF.le.trans h₅) (by positivity)).trans_eq (by ring)

/-- The sharper O(d^(-1-α)) cutoff error follows by estimating the
differentiated kernel on the slab. One may replace the compact wave
coefficient by the fixed one after paying the frequency difference. -/
theorem coefficient_error (ha : 1 < α) (hu : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d B k f μ e : ℝ} {φ p : ℝ → ℝ} {u : ℝ → ℂ}
      {I : Set ℝ} {Z : Event → ℝ}, 0 < d → Admissible e I p Z →
      Band.SmoothWave e φ (α-1) f μ u → (∀ y, |p y| ≤ B) →
      |compactWave α d k p u - β₁ α (harmonic f p u)| ≤ C * B * (d^(-1-α)+|k-f|) := by
  obtain ⟨C,hC,h⟩ := center_asymptotic ha hu
  obtain ⟨D,hD,h'⟩ := β₁_lipschitz ha
  refine ⟨4*(C+D),by positivity,?_⟩
  intro d B k f μ e φ p u I Z hd A hw hp
  have hB := (abs_nonneg _).trans (hp 0)
  have hm (l) := (harmonic_moving A hw hp l).toUniform
  have h₁ : |compactWave α d k p u - β₁ α (harmonic k p u)| ≤ C*(B*4)*d^(-1-α) :=
    (EarlyStretch.box_of_norm (h hd (hm k) (harmonic_thin A k u) (harmonic_core A k u))).c
  have h₂ : |β₁ α (harmonic k p u) - β₁ α (harmonic f p u)| ≤ D*(B*4*|k-f|) := by
    apply h' (hm k) (hm f) (by positivity)
    rw [harmonic_mode_eq,harmonic_mode_eq]
    refine mode_diff (fun y => ?_) _ _
    rw [Pi.mul_apply,Pi.mul_apply,abs_mul,abs_mul,← mul_add]
    by_cases hy : p y = 0
    · rw [hy,abs_zero,zero_mul]
      positivity
    exact mul_le_mul (hp y) (eigen_amplitude A hw hy) (by positivity) hB
  exact (abs_sub_le _ (β₁ α (harmonic k p u)) _).trans ((add_le_add h₁ h₂).trans (by
    linarith only [show 0 ≤ 4*C*B*|k-f| by positivity,
      show 0 ≤ 4*D*B*d^(-1-α) by positivity]))

end GsqgSingular.MovingProfile
end
