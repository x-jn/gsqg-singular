/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandWave

@[expose] public section

/-!
# Long waves and the second small-rate root

At zero shear the K-resolvent of a mean-normalized input with bounded
mass has a large mean and small relative variance. This yields a lower
bound on the inverse-form difference even for signed inputs.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace Topology
namespace GsqgSingular.Band

variable {q R ε k h δ t u μ : ℝ} {ν : Measure ℝ} {x y z w : Space ν}

theorem power_vs_sq (s : Scales q R ε) (hk : 0 < k) (hkh : k ≤ h) :
    h ^ 2 * (h ^ q - k ^ q) ≤ h ^ q * (h ^ 2 - k ^ 2) := by
  have hh := hk.trans_le hkh
  have he (x : ℝ) (hx : 0 < x) : x ^ q * x ^ (2 - q) = x ^ 2 := by
    rw [← rpow_add hx, show q + (2-q) = 2 by ring, rpow_two]
  have hpow := rpow_le_rpow hk.le hkh (show 0 ≤ 2 - q by linarith [s.exponent.2])
  have hi := mul_le_mul_of_nonneg_left hpow (mul_nonneg (rpow_nonneg hh.le q) (rpow_nonneg hk.le q))
  rw [mul_assoc, he k hk,mul_comm (h ^ q) (k ^ q),mul_assoc,he h hh] at hi
  linarith only [hi]

def longFloor (q R : ℝ) := d q / 3 * oddLow q R

theorem longFloor_pos (s : Scales q R ε) : 0 < longFloor q R :=
  mul_pos (div_pos (d_pos s.exponent) (by norm_num)) (oddLow_pos s.exponent s.Rpos)

structure Long (q R δ : ℝ) : Prop where
  pos : 0 < δ
  mean : 2 * L q 1 0 * δ ^ q ≤ d q / 3
  smooth : 4 * oddHigh q ^ 2 * δ ^ 2 ≤ oddLow q R * gap q R
  domination : 16 * L q 1 0 * δ ^ q * oddHigh q ^ 2 < longFloor q R * oddLow q R

theorem long_exists (s : Scales q R ε) {l : ℝ} (hl : 0 < l) : ∃ δ < l, Long q R δ := by
  have hq := s.exponent.1
  have ha : Continuous (fun x : ℝ => 2 * L q 1 0 * x ^ q) := by fun_prop
  have hb : Continuous (fun x : ℝ => 4 * oddHigh q ^ 2 * x ^ 2) := by fun_prop
  have hc : Continuous (fun x : ℝ => 16 * L q 1 0 * x ^ q * oddHigh q ^ 2) := by fun_prop
  have h₁ : ∀ᶠ x in 𝓝[>] (0:ℝ), 2 * L q 1 0 * x ^ q < d q / 3 :=
    ha.continuousWithinAt.eventually (gt_mem_nhds (by
      simp only [zero_rpow hq.ne',mul_zero]
      exact div_pos (d_pos s.exponent) (by norm_num)))
  have h₂ : ∀ᶠ x in 𝓝[>] (0:ℝ), 4 * oddHigh q ^ 2 * x ^ 2 < oddLow q R * gap q R :=
    hb.continuousWithinAt.eventually (gt_mem_nhds (by
      simp only [zero_pow (by decide : 2 ≠ 0),mul_zero]
      exact mul_pos (oddLow_pos s.exponent s.Rpos) s.gap_pos))
  have h₃ : ∀ᶠ x in 𝓝[>] (0:ℝ),
      16 * L q 1 0 * x ^ q * oddHigh q ^ 2 < longFloor q R * oddLow q R :=
    hc.continuousWithinAt.eventually (gt_mem_nhds (by
      simp only [zero_rpow hq.ne',mul_zero,zero_mul]
      exact mul_pos (longFloor_pos s) (oddLow_pos s.exponent s.Rpos)))
  have he : ∀ᶠ x in 𝓝[>] (0:ℝ), x < l ∧ Long q R x := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hl),h₁,h₂,h₃]
      with x hx hx' h₁' h₂' h₃'
    exact ⟨hx',hx,h₁'.le,h₂'.le,h₃'⟩
  exact he.exists

variable [IsProbabilityMeasure ν]

theorem long_rates (s : Scales q R ε) (p : Profile ε ν) (hd : Long q R δ)
    (hk : 0 < k) (hkd : k ≤ δ) (hb : k ≤ kc ν q 0) :
    longFloor q R * k ^ 2 ≤ tauSq ν q k 0 ∧
    tauSq ν q k 0 ≤ 4 * d q * oddHigh q * k ^ 2 := by
  have hR := hb.trans (kc_lt s p le_rfl).le
  have hm := (m_frequency s p (shear_range s p ⟨le_rfl,(Bstar_pos s p).le⟩)
    le_rfl hk.le hR).2
  rw [zero_rpow s.exponent.1.ne',sub_zero] at hm
  have hc := mul_le_mul_of_nonneg_left (rpow_le_rpow hk.le hkd s.exponent.1.le)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (L_nonneg s.exponent 1 0))
  have hn : d q / 3 ≤ -m ν q k 0 := by
    linarith only [hm,hc,hd.mean,m_origin s p]
  constructor
  · refine le_trans ?_ (tauSq_closed s p hk le_rfl hb).2.1
    rw [longFloor,mul_assoc,Klo,mul_zero,zero_add]
    exact mul_le_mul_of_nonneg_right hn
      (mul_nonneg (oddLow_pos s.exponent s.Rpos).le (sq_nonneg _))
  rw [mul_assoc (4 * d q)]
  simpa only [Khi,mul_zero,zero_add] using tauSq_upper s p hk le_rfl hb

theorem Response.long_norm (hy : Response ν q k 0 x y) (s : Scales q R ε)
    (p : Profile ε ν) (hk : 0 < k) (hr : k ≤ R)
    (hx : ⟪e ν,x⟫_ℝ = 1) (hx' : ‖x‖ ^ 2 ≤ 2) :
    1 ≤ 2 * oddHigh q ^ 2 * k ^ 4 * ‖y‖ ^ 2 ∧
    gap q R * variance ν y ≤ 2 * oddHigh q * k ^ 2 * ‖y‖ ^ 2 := by
  have hi := hy.lower s p hk le_rfl hx
  rw [Khi,mul_zero,zero_add] at hi
  have he : x ≠ 0 := by intro h; simp [h] at hx
  have hp := hy.positive s p hk le_rfl he
  have hc : ⟪x,y⟫_ℝ ^ 2 ≤ 2 * ‖y‖ ^ 2 := by
    refine (pow_le_pow_left₀ hp.le (real_inner_le_norm x y) 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hx' (sq_nonneg _)
  have ho := mul_nonneg (oddHigh_pos s).le (sq_nonneg k)
  constructor
  · linarith only [pow_le_pow_left₀ zero_le_one hi 2,
      mul_le_mul_of_nonneg_left hc (sq_nonneg (oddHigh q * k ^ 2))]
  have hg := K_gap s p (Lp.memLp y) ⟨hk.le,hr⟩ le_rfl
  rw [hy.self s p,mass_space] at hg
  linarith only [hg,mul_le_mul_of_nonneg_right hi hp.le,
    mul_le_mul_of_nonneg_left hc ho,mul_nonneg (Klo_pos s hk le_rfl).le (sq_nonneg ‖y‖)]

theorem Response.long_increment (hy : Response ν q k 0 x y) (hz : Response ν q h 0 x z)
    (s : Scales q R ε) (p : Profile ε ν) (hd : Long q R δ)
    (hk : 0 < k) (hkh : k ≤ h) (hhd : h ≤ δ) (hr : h ≤ R)
    (hx : ⟪e ν,x⟫_ℝ = 1) (hx' : ‖x‖ ^ 2 ≤ 2) :
    oddLow q R * (h ^ 2 - k ^ 2) ≤
      4 * oddHigh q ^ 2 * h ^ 4 * (⟪x,y⟫_ℝ - ⟪x,z⟫_ℝ) := by
  have hh := hk.trans_le hkh
  obtain ⟨hi,hv⟩ := hz.long_norm s p hh hr hx hx'
  have ho := oddHigh_pos s
  have h₁ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le hhd 2)
    (by positivity : 0 ≤ 4 * oddHigh q ^ 2)).trans hd.smooth
  have h₂ : 2 * oddHigh q * variance ν z ≤ oddLow q R * ‖z‖ ^ 2 := by
    apply le_of_mul_le_mul_left _ s.gap_pos
    linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg ‖z‖),
      mul_le_mul_of_nonneg_left hv ho.le]
  have hΔ := sub_nonneg.mpr (pow_le_pow_left₀ hk.le hkh 2)
  have h₃ : oddLow q R * (h ^ 2 - k ^ 2) * ‖z‖ ^ 2 ≤ 2 * (⟪x,y⟫_ℝ - ⟪x,z⟫_ℝ) := by
    linarith only [(hy.diff hz s p hk.le hkh hr le_rfl).1,mul_le_mul_of_nonneg_right h₂ hΔ]
  have h₄ := mul_le_mul_of_nonneg_left hi (mul_nonneg (oddLow_pos s.exponent s.Rpos).le hΔ)
  have h₅ := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ oddHigh q ^ 2 * h ^ 4)
  linarith only [h₄,h₅]

theorem tauSq_rises (s : Scales q R ε) (p : Profile ε ν) (hd : Long q R δ)
    (hk : 0 < k) (hkh : k < h) (hhd : h ≤ δ) (hb : h ≤ kc ν q 0) :
    tauSq ν q k 0 < tauSq ν q h 0 := by
  have hh := hk.trans hkh
  have hr := hb.trans (kc_lt s p le_rfl).le
  obtain ⟨x,y,hl⟩ := (tauSq_closed s p hk le_rfl (hkh.le.trans hb)).2.2.2
  obtain ⟨u,v,hl'⟩ := (tauSq_closed s p hh le_rfl hb).2.2.2
  obtain ⟨z,hz⟩ := response_exists s p hh hr le_rfl x
  have hx := (hl.variance s p hk (hkh.le.trans hr) le_rfl).2.1
  have h₁ := hl.response.long_increment hz s p hd hk hkh.le hhd hr hl.mean_one hx
  have h₂ := (long_rates s p hd hh hhd hb).1
  have h₃ := (hl.D_difference s p hk (hkh.le.trans hr) le_rfl hk.le hkh.le hr).2
  have h₄ := hl'.test s p hh.le le_rfl hz
  have ho := oddHigh_pos s
  have hL := L_pos s.exponent zero_lt_one 0
  have hΔ := sub_pos.mpr (pow_lt_pow_left₀ hkh hk.le (by decide : 2 ≠ 0))
  have hc : 16 * L q 1 0 * h ^ q * oddHigh q ^ 2 < longFloor q R * oddLow q R := by
    refine lt_of_le_of_lt ?_ hd.domination
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (rpow_le_rpow hh.le hhd s.exponent.1.le) (by positivity)) (sq_nonneg _)
  have h₅ := mul_le_mul_of_nonneg_left (power_vs_sq s hk hkh.le)
    (by positivity : 0 ≤ 16 * L q 1 0 * oddHigh q ^ 2)
  have h₆ := mul_lt_mul_of_pos_right hc hΔ
  have h₇ := mul_le_mul_of_nonneg_left h₁ (longFloor_pos s).le
  have h₈ : 4 * L q 1 0 * (h ^ q - k ^ q) <
      longFloor q R * h ^ 2 * (⟪x,y⟫_ℝ - ⟪x,z⟫_ℝ) := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 4 * oddHigh q ^ 2 * h ^ 2)
    linarith only [h₅,h₆,h₇]
  have h₉ : 0 ≤ ⟪x,y⟫_ℝ - ⟪x,z⟫_ℝ := by
    apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 4 * oddHigh q ^ 2 * h ^ 4)
    exact le_trans (mul_nonneg (oddLow_pos s.exponent s.Rpos).le hΔ.le) h₁
  have hp := hl.response.positive s p hk le_rfl hl.nonzero
  by_contra! hn
  linarith only [hl.diag s p,h₃,h₄,h₈,mul_le_mul_of_nonneg_right hn hp.le,
    mul_le_mul_of_nonneg_right h₂ h₉]

end GsqgSingular.Band
