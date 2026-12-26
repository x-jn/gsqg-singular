/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandRates

@[expose] public section

/-!
# A uniform gap above the zero-shear cutoff

The constants here depend on q and R alone. In particular they do not
depend on the thickness, density, frequency, shear, or distance δ.
-/

noncomputable section
open Set MeasureTheory Real
namespace GsqgSingular.Band

variable {ν : Measure ℝ} {ε q R δ k B : ℝ} {f g : ℝ → ℝ}

def cutoffFloor (q : ℝ) : ℝ := (d q / (3 * L q 1 0)) ^ (1 / q)

def highFloor (q R : ℝ) : ℝ :=
  min (d q) (min (derivativeLow q R) (floorK q R (cutoffFloor q)))

theorem cutoffFloor_pos (hq : q ∈ Ioo (0:ℝ) 1) : 0 < cutoffFloor q :=
  rpow_pos_of_pos (div_pos (d_pos hq) (mul_pos (by norm_num) (L_pos hq zero_lt_one _))) _

theorem highFloor_pos (s : Scales q R ε) : 0 < highFloor q R :=
  lt_min (d_pos s.exponent) (lt_min (derivativeLow_pos s)
    (floorK_pos s (cutoffFloor_pos s.exponent)))

variable [IsProbabilityMeasure ν]

theorem cutoffFloor_le (s : Scales q R ε) (p : Profile ε ν) :
    cutoffFloor q ≤ kc ν q 0 := by
  have h₀ := kc_nonneg ν q 0
  have hd := d_pos s.exponent
  have h₁ := (m_frequency s p ⟨le_rfl,by positivity⟩ (le_refl 0) h₀ (kc_lt s p le_rfl).le).2
  rw [kc_root s p ⟨le_rfl,(Bstar_pos s p).le⟩,zero_rpow s.exponent.1.ne',sub_zero] at h₁
  have hL := L_pos s.exponent zero_lt_one 0
  have h₂ : d q / (3 * L q 1 0) ≤ kc ν q 0 ^ q := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [h₁,m_origin s p]
  have hq := s.exponent.1
  have h₃ := rpow_le_rpow (by positivity) h₂ (by positivity : 0 ≤ (1:ℝ) / q)
  rw [← rpow_mul h₀,mul_one_div_cancel hq.ne',rpow_one] at h₃
  exact h₃

theorem high_gap (s : Scales q R ε) (p : Profile ε ν)
    (hδ : δ ∈ Icc (0:ℝ) 1) (hk : kc ν q 0 + δ ≤ k) (hB : 0 ≤ B)
    (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    (3/4 * B + highFloor q R * δ) * (mass ν f + mass ν g) ≤ block ν q k B f g := by
  have hc := kc_pos s p le_rfl (Bstar_pos s p)
  have h₀ := (le_add_of_nonneg_right hδ.1).trans hk
  have hk' := hc.le.trans h₀
  have h₁ : highFloor q R * δ ≤ highFloor q R := mul_le_of_le_one_right
    (highFloor_pos s).le hδ.2
  have hd := d_pos s.exponent
  rw [mul_add,block]
  rcases le_total R k with hr | hr
  · have h₂ : highFloor q R * δ ≤ d q := h₁.trans (min_le_left _ _)
    refine add_le_add (le_trans ?_ (D_high s p hf hr hB))
      (le_trans ?_ (form_high s p hg hr hB (le_refl 0)))
    · exact mul_le_mul_of_nonneg_right (by linarith) (mass_nonneg ν f)
    exact mul_le_mul_of_nonneg_right (by linarith) (mass_nonneg ν g)
  have hm := (m_frequency s p ⟨le_rfl,by positivity⟩ hc.le h₀ hr).1
  rw [kc_root s p ⟨le_rfl,(Bstar_pos s p).le⟩,sub_zero] at hm
  have h₂ : highFloor q R * δ ≤ m ν q k 0 := by
    calc
      _ ≤ derivativeLow q R * δ := mul_le_mul_of_nonneg_right
        ((min_le_right _ _).trans (min_le_left _ _)) hδ.1
      _ ≤ derivativeLow q R * (k-kc ν q 0) :=
        mul_le_mul_of_nonneg_left (by linarith) (derivativeLow_pos s).le
      _ ≤ slope q R * (k^q - kc ν q 0 ^ q) := by
        rw [derivativeLow,mul_assoc]
        exact mul_le_mul_of_nonneg_left (frequency_power s hc le_rfl h₀ hr).1
          (slope_pos s.exponent R).le
      _ ≤ _ := hm
  have h₃ : highFloor q R * δ ≤ oddLow q R * k ^ 2 := by
    refine (h₁.trans ((min_le_right _ _).trans (min_le_right _ _))).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (cutoffFloor_pos s.exponent).le
      ((cutoffFloor_le s p).trans h₀) _) (oddLow_pos s.exponent s.Rpos).le
  refine add_le_add (le_trans ?_ (m_test s p hk' hB hf))
    (le_trans ?_ (K_coercive s p hg ⟨hk',hr⟩ hB))
  · exact mul_le_mul_of_nonneg_right (by linarith [(m_shear s p hk' le_rfl hB).1])
      (mass_nonneg ν f)
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl h₃) (mass_nonneg ν g)

def harmonicGap (q R : ℝ) := highFloor q R * min 1 (cutoffFloor q / 2)

theorem harmonicGap_pos (s : Scales q R ε) : 0 < harmonicGap q R :=
  mul_pos (highFloor_pos s) (lt_min zero_lt_one (half_pos (cutoffFloor_pos s.exponent)))

/-- Every second or higher harmonic of a wave in the selected window
is separated from instability, uniformly for all nonnegative shears. -/
theorem high_harmonics (s : Scales q R ε) (p : Profile ε ν)
    (hk : 3/4 * kc ν q 0 ≤ k) (hB : 0 ≤ B) {n : ℕ} (hn : 2 ≤ n)
    (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    (3/4 * B + harmonicGap q R) * (mass ν f + mass ν g) ≤
      block ν q (n*k) B f g := by
  have hc := cutoffFloor_pos s.exponent
  have hk₀ := hc.trans_le (cutoffFloor_le s p)
  have h₂ : (2:ℝ) ≤ n := by exact_mod_cast hn
  refine high_gap s p ⟨(lt_min zero_lt_one (half_pos hc)).le,min_le_left _ _⟩ ?_ hB hf hg
  have h₁ := mul_le_mul h₂ hk (by positivity) (by positivity)
  linarith only [h₁,cutoffFloor_le s p,min_le_right (1:ℝ) (cutoffFloor q/2)]

end GsqgSingular.Band
