/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothFormula

@[expose] public section

/-! # Two-sided pointwise control of the phase on the upper strip -/

noncomputable section
open Set MeasureTheory Filter Real
open scoped InnerProductSpace
namespace GsqgSingular.Band

variable {ε q R k μ t : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℂ}
  [IsProbabilityMeasure (density φ)] {x y : Space (density φ)}

theorem SmoothWave.angle (hw : SmoothWave ε φ q k μ f)
    (s : Scales q R ε) (h : Bump ε φ) (hk : 0 < k) (hc : k ≤ kc (density φ) q 0)
    (hμ : 0 < μ) (hx : ⟪e (density φ),x⟫_ℝ = 1) (hm : Mode (density φ) q k 0 μ x y)
    (ht : 0 < t) (he : f =ᵐ[both (density φ)] t • parity x y) :
    ∀ z ∈ I ε, (f z).im / (μ*(f z).re) ∈
      Icc ((1/8) / Khi q k 0 / 2) (2 / Klo q R k 0 / (1/8)) := by
  have h₁ := (hm.level s h.profile hμ hx).even_bounds s h.profile hk
    (hc.trans (kc_lt s h.profile le_rfl).le) (shear_active s h.profile hk le_rfl hc)
  have h₂ := (hm.level s h.profile hμ hx).odd_bounds s h.profile hk
    (hc.trans (kc_lt s h.profile le_rfl).le) (shear_active s h.profile hk le_rfl hc)
  have h₃ := Khi_pos s hk (le_rfl : (0:ℝ) ≤ 0)
  have h₄ := Klo_pos s hk (le_rfl : (0:ℝ) ≤ 0)
  have hf := hw.smooth.continuous
  refine h.Icc_of_ae s.pos (f := fun z => (f z).im / (μ*(f z).re))
    (ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun z hz => (mul_pos hμ (hw.positive z hz)).ne')) ?_
  filter_upwards [h.profile.strip,(ae_add_measure_iff.mp he).1,h₁,h₂,
    Lp.coeFn_smul μ⁻¹ y] with z hz he' hx' hy' hy
  rw [hy,Pi.smul_apply,smul_eq_mul] at hy'
  rw [he',Pi.smul_apply,parity_pos _ _ (by linarith [(s.point hz).1])]
  have hx₀ : 0 < x z := (by norm_num : (0:ℝ) < 1/8).trans_le hx'.1
  have hy₀ : 0 < μ⁻¹ * y z := (by positivity : 0 < (1/8:ℝ)/Khi q k 0).trans_le hy'.1
  have hid : (t • ((x z:ℂ) + Complex.I * (y z:ℂ))).im /
      (μ * (t • ((x z:ℂ) + Complex.I * (y z:ℂ))).re) = μ⁻¹ * y z / x z := by
    simp [Complex.real_smul]
    field_simp
  rw [hid]
  exact ⟨div_le_div₀ hy₀.le hy'.1 hx₀ hx'.2,
    div_le_div₀ (by positivity) hy'.2 (by norm_num) hx'.1⟩

theorem high_angle (s : Scales q R ε) (h : Bump ε φ) :
    ∃ c > 0, ∃ C > 0, ∀ {k μ t : ℝ} {x y : Space (density φ)} {f : ℝ → ℂ},
      3/4 * kc (density φ) q 0 ≤ k → 0 < μ → ⟪e (density φ),x⟫_ℝ = 1 →
      Mode (density φ) q k 0 μ x y → 0 < t → (f =ᵐ[both (density φ)] t • parity x y) →
      SmoothWave ε φ q k μ f →
      ∀ z ∈ I ε, (f z).im ∈ Icc (c*μ*(f z).re) (C*μ*(f z).re) := by
  let k₀ := 3/4 * kc (density φ) q 0
  have h₀ : 0 < k₀ := mul_pos (by norm_num)
    (kc_pos s h.profile le_rfl (Bstar_pos s h.profile))
  have h₁ := Khi_pos s s.Rpos (le_rfl : (0:ℝ) ≤ 0)
  have h₂ := Klo_pos s h₀ (le_rfl : (0:ℝ) ≤ 0)
  refine ⟨(1/8) / Khi q R 0 / 2,by positivity,2 / Klo q R k₀ 0 / (1/8),by positivity,?_⟩
  intro k μ t x y f hk hμ hx hm ht he hw z hz
  have hk' := h₀.trans_le hk
  have hx₀ : x ≠ 0 := fun hh => by simp [hh] at hx
  have hc := (mode_in_band s h.profile hk' le_rfl hμ hx₀ hm).le
  obtain ⟨ha,hb⟩ := hw.angle s h hk' hc hμ hx hm ht he z hz
  have hi := Khi_mono s hk'.le (hc.trans (kc_lt s h.profile le_rfl).le) 0
  have hl : Klo q R k₀ 0 ≤ Klo q R k 0 :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀.le hk 2)
      (oddLow_pos s.exponent s.Rpos).le)
  have hv := mul_pos hμ (hw.positive z hz)
  rw [mem_Icc,mul_assoc,mul_assoc,← le_div_iff₀ hv,← div_le_iff₀ hv]
  exact ⟨(div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_left (by norm_num) (Khi_pos s hk' le_rfl) hi) (by norm_num)).trans ha,
    hb.trans (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) h₂ hl) (by norm_num))⟩

end GsqgSingular.Band
