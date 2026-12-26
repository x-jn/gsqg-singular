/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandVariation

@[expose] public section

/-!
# Growth estimates uniform across stabilization

The phase rate cannot rise with shear near the upper cutoff. Where it
can rise, the zero-shear growth is bounded below by a fixed multiple of
the squared frequency. This removes the square-root loss in the shear
bound, even as the frequency tends to zero.
-/

noncomputable section
open Set MeasureTheory Real
open scoped InnerProductSpace
namespace GsqgSingular.Band

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
variable {q R ε k δ b B : ℝ}

def sigma (ν : Measure ℝ) [IsProbabilityMeasure ν] (q k B : ℝ) :=
  k * √(tauSq ν q k B)

theorem tauSq_nonneg (s : Scales q R ε) (p : Profile ε ν) (hk : 0 < k) (hB : 0 ≤ B) :
    0 ≤ tauSq ν q k B := by
  obtain h | h := le_total k (kc ν q B)
  · exact (tauSq_closed s p hk hB h).1
  exact (tauSq_stable s p hk hB h).symm.le

theorem sigma_nonneg (ν : Measure ℝ) [IsProbabilityMeasure ν] (q B : ℝ) (hk : 0 ≤ k) :
    0 ≤ sigma ν q k B := mul_nonneg hk (sqrt_nonneg _)

theorem sigma_sq (s : Scales q R ε) (p : Profile ε ν) (hk : 0 < k) (hB : 0 ≤ B) :
    sigma ν q k B ^ 2 = k ^ 2 * tauSq ν q k B := by
  rw [sigma,mul_pow,sq_sqrt (tauSq_nonneg s p hk hB)]

theorem sigma_square_bound (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hb : 0 ≤ b) (hbB : b ≤ B) :
    |sigma ν q k B ^ 2 - sigma ν q k b ^ 2| ≤ shearBound q R * (B-b) * k ^ 2 := by
  rw [sigma_sq s p hk (hb.trans hbB),sigma_sq s p hk hb,← mul_sub,abs_mul,
    abs_of_nonneg (sq_nonneg _),mul_comm]
  exact mul_le_mul_of_nonneg_right (tauSq_shear s p hk hb hbB) (sq_nonneg _)

theorem shear_no_rise (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hb : 0 ≤ b) (hbB : b ≤ B)
    (ht : tauSq ν q k b ≤ 3/10 * floorK q R k ^ 2) :
    tauSq ν q k B ≤ tauSq ν q k b := by
  have hB := hb.trans hbB
  rcases le_total k (kc ν q B) with hr | hr
  · have hR := hr.trans (kc_lt s p hB).le
    obtain ⟨x,y,hl⟩ := (tauSq_closed s p hk hb (hr.trans (kc_anti s p hb hbB))).2.2.2
    obtain ⟨z,w,hl'⟩ := (tauSq_closed s p hk hB hr).2.2.2
    obtain ⟨v,hv⟩ := response_exists s p hk hR hb z
    have hΔ := sub_nonneg.mpr hbB
    have h₁ := hl.test s p hk.le hb hv
    have h₂ := (hv.shear hl'.response s p hk.le hb hbB).2
    obtain ⟨h₃,h₄,_⟩ := hl'.variance s p hk hR hB
    have h₅ := hv.sq_bound s p hk le_rfl hR hb h₄
    have h₆ := hl'.response.sq_bound s p hk le_rfl hR hB h₄
    have hp := floorK_pos s hk
    have h₇ : floorK q R k ^ 2 * (‖v‖ * ‖w‖) ≤ 2 := by
      rw [mul_comm,← le_div_iff₀ (by positivity : 0 < floorK q R k ^ 2)]
      linarith only [h₅,h₆,sq_nonneg (‖v‖ - ‖w‖)]
    have h₈ := mul_le_mul_of_nonneg_right ht (mul_nonneg (norm_nonneg v) (norm_nonneg w))
    have h₉ : tauSq ν q k b * (‖v‖ * ‖w‖) ≤ 3/5 := by linarith only [h₈,h₇]
    have h₁₀ := (Y_bounds s p (Lp.memLp z)).1
    rw [mass_space] at h₁₀
    have h₁₁ : 3/4 ≤ Y ν z := by linarith only [h₃,h₁₀]
    apply le_of_mul_le_mul_right _ (hl'.response.positive s p hk hB hl'.nonzero)
    linarith only [hl'.diag s p,D_shear ν q k b B z,h₁,
      mul_le_mul_of_nonneg_left h₂ hl.nonneg,mul_le_mul_of_nonneg_left h₉ hΔ,
      mul_le_mul_of_nonneg_left h₁₁ hΔ]
  rw [tauSq_stable s p hk hB hr]
  exact tauSq_nonneg s p hk hb

def growthFloor (q R δ : ℝ) := min (longFloor q R) (3/10 * oddLow q R ^ 2 * δ ^ 2)

theorem growthFloor_pos (s : Scales q R ε) (hd : Long q R δ) :
    0 < growthFloor q R δ := by
  have := oddLow_pos s.exponent s.Rpos
  have := hd.pos
  exact lt_min (longFloor_pos s) (by positivity)

theorem rising_lower (s : Scales q R ε) (p : Profile ε ν) (hd : Long q R δ)
    (hk : 0 < k) (hB : 0 ≤ B) (h : tauSq ν q k 0 < tauSq ν q k B) :
    √(growthFloor q R δ) * k ^ 2 ≤ sigma ν q k 0 := by
  have hb : k ≤ kc ν q 0 := by
    by_contra! ht
    rw [tauSq_stable s p hk le_rfl ht.le,tauSq_stable s p hk hB
      ((kc_anti s p le_rfl hB).trans ht.le)] at h
    exact (lt_irrefl _) h
  have hc : growthFloor q R δ * k ^ 2 ≤ tauSq ν q k 0 := by
    rcases le_total k δ with hkδ | hδk
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
        (long_rates s p hd hk hkδ hb).1
    have ht := lt_of_not_ge (fun hh => h.not_ge (shear_no_rise s p hk le_rfl hB hh))
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans ?_
    apply le_trans _ ht.le
    unfold floorK
    have hu := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.pos.le hδk 2)
      (by positivity : 0 ≤ oddLow q R ^ 2 * k ^ 2)
    linarith only [hu]
  have h' := sqrt_le_sqrt hc
  rw [sqrt_mul (growthFloor_pos s hd).le,sqrt_sq hk.le] at h'
  rw [sigma,sq,mul_left_comm]
  exact mul_le_mul_of_nonneg_left h' hk.le

theorem sigma_variation (s : Scales q R ε) (p : Profile ε ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ k > 0, ∀ B ≥ 0,
      sigma ν q k B ≤ sigma ν q k 0 + C * min B (k * √B) := by
  obtain ⟨δ,_,hd⟩ := long_exists s zero_lt_one
  let A := shearBound q R
  let a := √(growthFloor q R δ)
  let C := max (√A) (A / a)
  have hA : 0 < A := shearBound_pos s
  have ha : 0 < a := sqrt_pos.mpr (growthFloor_pos s hd)
  have hC : 0 < C := (sqrt_pos.mpr hA).trans_le (le_max_left _ _)
  refine ⟨C,hC,fun k hk B hB => ?_⟩
  have h₀ := sigma_nonneg ν q 0 hk.le
  have h₁ := sigma_nonneg ν q B hk.le
  have h₂ : sigma ν q k B ^ 2 - sigma ν q k 0 ^ 2 ≤ A * B * k ^ 2 := by
    have h := (le_abs_self _).trans (sigma_square_bound s p hk le_rfl hB)
    rwa [sub_zero] at h
  obtain h | h := le_or_gt (sigma ν q k B) (sigma ν q k 0)
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  have h₃ := sub_pos.mpr h
  have h₄ : tauSq ν q k 0 < tauSq ν q k B := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg k)
    rw [← sigma_sq s p hk le_rfl,← sigma_sq s p hk hB]
    exact pow_lt_pow_left₀ h h₀ (by decide)
  have h₅ : a * k ^ 2 ≤ sigma ν q k 0 := rising_lower s p hd hk hB h₄
  have h₆ : sigma ν q k B - sigma ν q k 0 ≤ A / a * B := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hk)
    linarith only [h₂,mul_le_mul_of_nonneg_right h₅ h₃.le,mul_nonneg h₃.le h₁]
  have h₇ : sigma ν q k B - sigma ν q k 0 ≤ √A * (k * √B) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt hA.le,sq_sqrt hB]
    linarith only [h₂,mul_nonneg h₃.le h₀]
  rw [← sub_le_iff_le_add',mul_min_of_nonneg _ _ hC.le]
  exact le_min (h₆.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hB))
    (h₇.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))

end GsqgSingular.Band
