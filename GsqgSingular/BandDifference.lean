/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandLevel

@[expose] public section

/-!
# Two finite-difference estimates for the rate

The odd kernel changes on the k² scale, while the even one changes
on the k^q scale. On every mean-normalized level the variance can be
absorbed into the positive increment of the even kernel.
-/

noncomputable section
open Set MeasureTheory Real
open scoped InnerProductSpace
namespace GsqgSingular.Band

variable {ν : Measure ℝ} {q R ε k h j B t u : ℝ} {x y z w : Space ν}

theorem oddHigh_pos (s : Scales q R ε) : 0 < oddHigh q := by
  have h := odd_upper s.exponent le_rfl zero_le_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 ≤ 1) (by norm_num)
  exact (odd_pos s.exponent le_rfl zero_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).trans_le (by simpa using h)

private theorem odd_point (s : Scales q R ε) (hk : 0 ≤ k) (hkh : k ≤ h) (hR : h ≤ R)
    (f : ℝ → ℝ) {w : ℝ × ℝ} (hw : w.1 ∈ I ε ∧ w.2 ∈ I ε) :
    oddLow q R * (h ^ 2 - k ^ 2) * av f w - oddHigh q * (h ^ 2 - k ^ 2) * dif f w
      ≤ pair q h 0 f w - pair q k 0 f w ∧
    pair q h 0 f w - pair q k 0 f w ≤ oddHigh q * (h ^ 2 - k ^ 2) * av f w := by
  obtain ⟨_,ha,hr,hr'⟩ := s.geom hw
  have hl := odd_lower s.exponent s.Rpos hk hkh hR (a_nonneg w) ha hr
  have hu := odd_upper s.exponent hk hkh (a_nonneg w) (by linarith : a w ≤ r w) hr'
  have hn := (mul_nonneg (oddLow_pos s.exponent s.Rpos).le
    (sub_nonneg.mpr (pow_le_pow_left₀ hk hkh 2))).trans hl
  have he : pair q h 0 f w - pair q k 0 f w =
      oddDiff q k h (a w) (r w) * (av f w - dif f w) := by
    rw [dif_eq]
    unfold pair gain oddDiff
    rw [dif_eq]
    ring
  rw [he, mul_sub _ (av f w) (dif f w)]
  exact ⟨sub_le_sub (mul_le_mul_of_nonneg_right hl (av_nonneg f w))
      (mul_le_mul_of_nonneg_right hu (dif_nonneg f w)),
    (sub_le_self _ (mul_nonneg hn (dif_nonneg f w))).trans
      (mul_le_mul_of_nonneg_right hu (av_nonneg f w))⟩

variable [IsProbabilityMeasure ν]

theorem K_diff (s : Scales q R ε) (p : Profile ε ν) {f : ℝ → ℝ} (hf : MemLp f 2 ν)
    (B : ℝ) (hk : 0 ≤ k) (hkh : k ≤ h) (hR : h ≤ R) :
    oddLow q R * (h ^ 2 - k ^ 2) * mass ν f - oddHigh q * (h ^ 2 - k ^ 2) * variance ν f
      ≤ K ν q h B f - K ν q k B f ∧
    K ν q h B f - K ν q k B f ≤ oddHigh q * (h ^ 2 - k ^ 2) * mass ν f := by
  have hi := pair_integrable s p hf h 0
  have hj := pair_integrable s p hf k 0
  have ha := (av_integrable hf).const_mul (oddLow q R * (h ^ 2 - k ^ 2))
  have hd := (dif_integrable hf).const_mul (oddHigh q * (h ^ 2 - k ^ 2))
  have hu := (av_integrable hf).const_mul (oddHigh q * (h ^ 2 - k ^ 2))
  have hl := integral_mono_ae (ha.sub hd) (hi.sub hj)
    (p.pairs.mono fun _ hw => (odd_point s hk hkh hR f hw).1)
  have hu' := integral_mono_ae (hi.sub hj) hu
    (p.pairs.mono fun _ hw => (odd_point s hk hkh hR f hw).2)
  simp only [Pi.sub_apply] at hl hu'
  rw [integral_sub ha hd, integral_sub hi hj, integral_const_mul, integral_const_mul,
    integral_av hf, integral_dif hf] at hl
  rw [integral_sub hi hj, integral_const_mul, integral_av hf] at hu'
  unfold K form
  rw [add_sub_add_left_eq_sub]
  exact ⟨hl,hu'⟩

theorem Response.diff (hy : Response ν q k B x y) (hz : Response ν q h B x z)
    (s : Scales q R ε) (p : Profile ε ν) (hk : 0 ≤ k) (hkh : k ≤ h) (hR : h ≤ R)
    (hB : 0 ≤ B) :
    oddLow q R * (h ^ 2 - k ^ 2) * ‖z‖ ^ 2 - oddHigh q * (h ^ 2 - k ^ 2) * variance ν z
      ≤ ⟪x,y⟫_ℝ - ⟪x,z⟫_ℝ ∧
    ⟪x,y⟫_ℝ - ⟪x,z⟫_ℝ ≤ oddHigh q * (h ^ 2 - k ^ 2) * ‖y‖ ^ 2 := by
  have h₁ := (K_diff s p (Lp.memLp z) B hk hkh hR).1
  have h₂ := (K_diff s p (Lp.memLp y) B hk hkh hR).2
  rw [mass_space, hz.self s p] at h₁
  rw [mass_space, hy.self s p] at h₂
  exact ⟨by linarith only [h₁,hy.comparison s p hk hB z],
    by linarith only [h₂,hz.comparison s p (hk.trans hkh) hB y]⟩

theorem Response.norm_bound (hy : Response ν q k B x y) (s : Scales q R ε)
    (p : Profile ε ν) (hk : k ∈ Icc 0 R) (hB : 0 ≤ B) :
    Klo q R k B * ‖y‖ ≤ ‖x‖ := by
  obtain he | hp := (norm_nonneg y).eq_or_lt
  · rw [← he,mul_zero]
    exact norm_nonneg _
  have h := K_coercive s p (Lp.memLp y) hk hB
  rw [hy.self s p, mass_space,sq, ← mul_assoc] at h
  exact le_of_mul_le_mul_right (h.trans (real_inner_le_norm _ _)) hp

theorem Level.variance (hl : Level ν q j B t x y) (s : Scales q R ε)
    (p : Profile ε ν) (hj : 0 < j) (hr : j ≤ R) (hB : 0 ≤ B) :
    1 ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ 2 ∧
    2 * L q 1 0 * Band.variance ν x ≤ slope q R * ‖x‖ ^ 2 := by
  have hv := variance_nonneg (Lp.memLp x)
  have h := D_gap s p (Lp.memLp x) ⟨hj.le,hr⟩ hB
  rw [hl.diag s p, mass_space] at h
  have hn := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl.nonneg)
    (hl.response.positive s p hj hB hl.nonzero).le
  have he : Band.variance ν x = ‖x‖ ^ 2 - 1 := by
    rw [Band.variance,mass_space,mean_space,hl.mean_one,one_pow]
  have h₁ : gap q R * Band.variance ν x ≤ 2 * d q * ‖x‖ ^ 2 := by
    linarith only [h,hn, mul_nonneg hB (sq_nonneg ‖x‖)]
  have hd := d_pos s.exponent
  have hL := L_nonneg s.exponent R 0
  have hs := slope_pos s.exponent R
  have hM := mul_nonneg hs.le (rpow_nonneg s.Rpos.le q)
  refine ⟨by linarith only [hv,he],?_,?_⟩
  · have hg : 4 * d q ≤ gap q R := by linarith only [s.tall,hd,hL]
    apply le_of_mul_le_mul_left _ hd
    linarith only [mul_le_mul_of_nonneg_right hg hv,h₁,congrArg (d q * ·) he]
  · have hg : 2 * L q 1 0 * (2 * d q) ≤ gap q R * slope q R :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith only [hd,hL,hM])
        (by have := L_nonneg s.exponent 1 0; positivity)) (gap_slope s.exponent R)
    apply le_of_mul_le_mul_left _ s.gap_pos
    linarith only [mul_le_mul_of_nonneg_right hg (sq_nonneg ‖x‖),
      mul_le_mul_of_nonneg_left h₁ (L_nonneg s.exponent 1 0)]

theorem Level.D_difference (hl : Level ν q j B t x y) (s : Scales q R ε)
    (p : Profile ε ν) (hj : 0 < j) (hr : j ≤ R) (hB : 0 ≤ B)
    (hk : 0 ≤ k) (hkh : k ≤ h) (hR : h ≤ R) :
    slope q R * (h ^ q - k ^ q) ≤ D ν q h B x - D ν q k B x ∧
    D ν q h B x - D ν q k B x ≤ 4 * L q 1 0 * (h ^ q - k ^ q) := by
  obtain ⟨hl₁,hl₂,hl₃⟩ := hl.variance s p hj hr hB
  have hd := D_diff s p (Lp.memLp x) B hk hkh hR
  rw [mass_space] at hd
  have hδ := sub_nonneg.mpr (rpow_le_rpow hk hkh s.exponent.1.le)
  exact ⟨by linarith only [hd.1,mul_le_mul_of_nonneg_left hl₃ hδ,
      mul_le_mul_of_nonneg_left hl₁ (mul_nonneg (slope_pos s.exponent R).le hδ)],
    by linarith only [hd.2,mul_le_mul_of_nonneg_left hl₂ (mul_nonneg (L_nonneg s.exponent 1 0) hδ)]⟩

end GsqgSingular.Band
