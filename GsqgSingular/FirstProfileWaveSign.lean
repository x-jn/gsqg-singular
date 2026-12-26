/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileModes
public import GsqgSingular.FirstProfileSign

@[expose] public section

/-!
# A positive lower-left coefficient for the true periodic wave
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set MeasureTheory GraphLevel Filter
open GraphKernel (firstWave)
open scoped Real ContDiff Topology

variable {P δ α e f lo hi κ μ : ℝ} {I : Set ℝ} {p φ : ℝ → ℝ}
  {Z : Event → ℝ} {u : ℝ → ℂ}

def waveFloor (α hi κ : ℝ) := Band.G (α-1) hi (11/10) * κ

def waveCap (α : ℝ) := Band.base (α-1) (9/10) + 1

theorem exponent (ha : 1 < α) (hu : α < 2) : α-1 ∈ Ioo (0:ℝ) 1 :=
  ⟨sub_pos.mpr ha,by linarith⟩

theorem waveFloor_pos (ha : 1 < α) (hu : α < 2) (hh : 0 ≤ hi) (hk : 0 < κ) :
    0 < waveFloor α hi κ := mul_pos (plane_pos (exponent ha hu) hh) hk

theorem waveCap_pos (ha : 1 < α) (hu : α < 2) : 0 < waveCap α :=
  add_pos (base_pos (exponent ha hu)) one_pos

theorem wave_density_bounds (ha : 1 < α) (hu : α < 2)
    (hδ : 0 < δ) (hd : δ ≤ 1) (hs : δ*P = 2*π)
    (hf : 0 < f) (hh : f ≤ hi) (hk : 0 < κ)
    (A : Admissible e I p Z) (hn : Normalized e p)
    (h : Band.SmoothWave e φ (α-1) f μ u) (hr : ∀ y ∈ Band.I e, κ ≤ (u y).re)
    (hsmall : δ^(α-1) * Riesz.modeConstant α ≤ min (waveFloor α hi κ/2) 1)
    (y : ℝ) :
    waveFloor α hi κ/2 * |p y| ≤ modeDensity α P δ f p u 0 y ∧
      modeDensity α P δ f p u 0 y ≤ waveCap α * |p y| := by
  by_cases hy : y ∈ bands e
  case neg => simp [modeDensity,A.support_bands hy]
  obtain ⟨hv,hne⟩ := vertical_range hδ hd A.narrow (Y := 0) (by norm_num) hy
  obtain ⟨h₁,h₂⟩ := band_distance A.narrow hy
  obtain ⟨h₃,h₄⟩ := plane_bounds (exponent ha hu) hf.le hh h₁ h₂
  obtain ⟨hn₀,hl,hr'⟩ := signed_amplitude A hn h hr hy
  let E := Riesz.modeError α δ f (0-y)
  have hE : ‖E‖ ≤ δ^(α-1) * Riesz.modeConstant α := by
    simpa [E] using Riesz.modeError_bound_delta ha hu hδ f hv 0
  have h₅ : |p y * (E * u y).re| ≤ |p y| * (δ^(α-1) * Riesz.modeConstant α) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
      ((norm_mul E (u y)).trans_le ((mul_le_of_le_one_right (norm_nonneg _) hn₀).trans hE)))
        (abs_nonneg _)
  have h₆ := mul_le_mul_of_nonneg_left (hsmall.trans (min_le_left ..)) (abs_nonneg (p y))
  have h₇ := mul_le_mul_of_nonneg_left (hsmall.trans (min_le_right ..)) (abs_nonneg (p y))
  have hG := plane_pos (exponent ha hu) (hf.le.trans hh)
  have hm := mul_le_mul h₃ hl (mul_nonneg hk.le (abs_nonneg _)) (hG.le.trans h₃)
  have hM := mul_le_mul h₄ hr' ((mul_nonneg hk.le (abs_nonneg _)).trans hl)
    ((hG.le.trans h₃).trans h₄)
  have heq : modeDensity α P δ f p u 0 y =
      Band.G (α-1) f |y| * (p y * (u y).re) + p y * (E * u y).re := by
    rw [modeDensity,Riesz.periodicMode_eq ha hu hδ hs f hv hne,add_mul,Complex.add_re,
      Complex.re_ofReal_mul,abs_of_pos hf]
    change p y * (Band.G (α-1) f |0-y| * (u y).re + (E * u y).re) = _
    rw [zero_sub,abs_neg]
    ring
  rw [heq]
  unfold waveFloor waveCap at *
  constructor <;> linarith only [hm,hM,h₆,h₇,(abs_le.mp h₅).1,(abs_le.mp h₅).2]

theorem waveShear_bounds (ha : 1 < α) (hu : α < 2) (hP : 0 < P) (hw : 5/2 < P)
    (hδ : 0 < δ) (hd : δ ≤ 1) (hs : δ*P = 2*π)
    (hl : 0 < lo) (hf : f ∈ Icc lo hi) (hk : 0 < κ)
    (A : Admissible e I p Z) (hn : Normalized e p) (hp : ContDiff ℝ ∞ p)
    (h : Band.SmoothWave e φ (α-1) f μ u) (hr : ∀ y ∈ Band.I e, κ ≤ (u y).re)
    (hsmall : δ^(α-1) * Riesz.modeConstant α ≤ min (waveFloor α hi κ/2) 1)
    {N : ℕ} (hN : f*P = 2*π*N) :
    waveShear α δ (leading hP f δ p (firstWave u)) ∈
      Icc (2*lo^2 * waveFloor α hi κ) (4*hi^2 * waveCap α) := by
  obtain ⟨h₁,h₂⟩ := waveShear_formula ha hu hP hw hδ hd hs A hp h.smooth hN
  have hf₀ := hl.trans_le hf.1
  obtain ⟨h₃,h₄⟩ := pair_mass A hn h₁
    (wave_density_bounds ha hu hδ hd hs hf₀ hf.2 hk A hn h hr hsmall)
  rw [div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h₃
  have hg := waveFloor_pos ha hu (hf₀.le.trans hf.2) hk
  have hG := waveCap_pos ha hu
  rw [h₂]
  constructor
  · exact mul_le_mul (by gcongr; exact hf.1) h₃ hg.le (by positivity)
  · refine (mul_le_mul_of_nonneg_left h₄ (by positivity)).trans ?_
    have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hf₀.le hf.2 2) hG.le
    linarith only [he]

end GsqgSingular.FirstProfile
