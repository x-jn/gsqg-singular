/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandVariation

@[expose] public section

/-!
# Coercivity on the center space

All constants are independent of the frequency and shear in the band.
Only L² normalization and the two mean-zero gaps are needed.
-/

noncomputable section
open Set MeasureTheory Real
open scoped InnerProductSpace
namespace GsqgSingular.Band

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
variable {q R ε k B a t : ℝ} {x y : Space ν}

theorem Response.rigidity (hy : Response ν q k B x y) (s : Scales q R ε)
    (p : Profile ε ν) (hk : 0 < k) (hr : k ≤ R) (hB : 0 ≤ B) (hx : ⟪e ν,x⟫_ℝ = 1) :
    ‖y‖ ^ 2 ≤ ratioK q R * ⟪x,y⟫_ℝ ^ 2 := by
  have he : x ≠ 0 := by intro h; simp [h] at hx
  have hp := hy.positive s p hk hB he
  have h₁ := K_coercive s p (Lp.memLp y) ⟨hk.le,hr⟩ hB
  rw [hy.self s p,mass_space] at h₁
  have h₂ := (hy.lower s p hk hB hx).trans
    (mul_le_mul_of_nonneg_right (Khi_le s k hB) hp.le)
  linarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg ‖y‖),
    mul_le_mul_of_nonneg_left h₁ (mul_nonneg (ratioK_pos s).le hp.le)]

theorem Level.center_D (hl : Level ν q k B t x y) (s : Scales q R ε)
    (p : Profile ε ν) (hk : 0 < k) (hr : k ≤ R) (hB : 0 ≤ B)
    (u : Space ν) (hu : ⟪y,u⟫_ℝ = 0) :
    d q * ‖u‖ ^ 2 ≤ (2 + 4 * ratioK q R) * D ν q k B u := by
  let c := ⟪e ν,u⟫_ℝ
  let u₀ := u - c • x
  have hc : mean ν u₀ = 0 := by
    unfold u₀
    rw [mean_space,inner_sub_right,real_inner_smul_right,hl.mean_one,mul_one,sub_self]
  have hp := hl.response.positive s p hk hB hl.nonzero
  have hx := (hl.variance s p hk hr hB).2.1
  have hy := hl.response.rigidity s p hk hr hB hl.mean_one
  have h₁ : c ^ 2 ≤ ratioK q R * ‖u₀‖ ^ 2 := by
    have he : ⟪y,u₀⟫_ℝ = -(c * ⟪x,y⟫_ℝ) := by
      unfold u₀
      rw [inner_sub_right,real_inner_smul_right,hu,zero_sub,real_inner_comm x y]
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm y u₀) 2
    rw [sq_abs,he,neg_sq,mul_pow,mul_pow] at h
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
    linarith only [h,mul_le_mul_of_nonneg_right hy (sq_nonneg ‖u₀‖)]
  have h₂ : ‖u‖ ^ 2 ≤ (2 + 4 * ratioK q R) * ‖u₀‖ ^ 2 := by
    have h := parallelogram_law_with_norm ℝ u₀ (c • x)
    rw [show u₀ + c • x = u from sub_add_cancel _ _,norm_smul,Real.norm_eq_abs,
      mul_pow,sq_abs] at h
    linarith only [h,h₁,sq_nonneg ‖u₀ - c • x‖,mul_le_mul_of_nonneg_left hx (sq_nonneg c)]
  have h₃ := D_mean_zero s p (Lp.memLp u₀) hk.le hB hc
  rw [mass_space] at h₃
  have h₄ : D ν q k B u₀ ≤ D ν q k B u := by
    obtain ⟨A,hs,hA⟩ := form_bilinear s p k B 2
    unfold u₀ D
    rw [← hA, ← hA,Hilbert.sub_sq _ hs,← weak_eq hs hA x,← weak_eq hs hA x,
      hl.eqn,hl.eqn,hu,real_inner_comm x y]
    linarith only [mul_nonneg (sq_nonneg c) (mul_nonneg hl.nonneg hp.le)]
  have h₅ : d q * ‖u₀‖ ^ 2 ≤ D ν q k B u :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity : 0 ≤ 3/4 * B))
      (sq_nonneg _)).trans (h₃.trans h₄)
  have := ratioK_pos s
  linarith only [mul_le_mul_of_nonneg_left h₂ (d_pos s.exponent).le,
    mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤ 2 + 4 * ratioK q R)]

theorem Level.center_K (hl : Level ν q k B t x y) (s : Scales q R ε)
    (p : Profile ε ν) (hk : 0 < k) (hr : k ≤ R) (hB : 0 ≤ B)
    (v : Space ν) (hv : ⟪x,v⟫_ℝ = 0) :
    d q * ‖v‖ ^ 2 ≤ K ν q k B v := by
  let w := e ν - (1/2:ℝ) • x
  have he : ‖e ν‖ ^ 2 = 1 := by
    rw [← mass_space, mass]
    have hz := integral_congr_ae (μ := ν)
      (f := fun z => e ν z ^ 2) (g := fun _ => (1:ℝ))
      ((e_ae ν).mono fun z hz => by simp [hz])
    rw [hz, integral_const,probReal_univ,one_smul]
  have hw : ‖w‖ ^ 2 ≤ 1/2 := by
    unfold w
    rw [norm_sub_sq_real,he,real_inner_smul_right,hl.mean_one,norm_smul,
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),mul_pow]
    linarith only [(hl.variance s p hk hr hB).2.1]
  have hm : ⟪e ν,v⟫_ℝ ^ 2 ≤ 1/2 * ‖v‖ ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm w v) 2
    have he' : ⟪w,v⟫_ℝ = ⟪e ν,v⟫_ℝ := by
      unfold w
      rw [inner_sub_left,real_inner_smul_left,hv,mul_zero,sub_zero]
    rw [sq_abs,he',mul_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_right hw (sq_nonneg _))
  have h := K_gap s p (Lp.memLp v) ⟨hk.le,hr⟩ hB
  rw [Band.variance,mean_space,mass_space] at h
  linarith only [h,mul_le_mul_of_nonneg_left hm s.gap_pos.le,
    mul_le_mul_of_nonneg_right s.gap_large (sq_nonneg ‖v‖),
    mul_nonneg (d_pos s.exponent).le (sq_nonneg ‖v‖),
    mul_nonneg (Klo_pos s hk hB).le (sq_nonneg ‖v‖)]

theorem Mode.center (hm : Mode ν q k B a x y) (s : Scales q R ε)
    (p : Profile ε ν) (hk : 0 < k) (hB : 0 ≤ B) (ha : 0 < a) (hx : ⟪e ν,x⟫_ℝ = 1)
    (u v : Space ν) (hu : ⟪y,u⟫_ℝ = 0) (hv : ⟪x,v⟫_ℝ = 0) :
    d q * (‖u‖ ^ 2 + ‖v‖ ^ 2) ≤ (2 + 4 * ratioK q R) * block ν q k B u v := by
  have he : x ≠ 0 := by intro h; simp [h] at hx
  have hr := ((mode_in_band s p hk hB ha he hm).trans (kc_lt s p hB)).le
  have hl := hm.level s p ha hx
  have h₁ := hl.center_D s p hk hr hB u (by rw [real_inner_smul_left,hu,mul_zero])
  have h₂ := hl.center_K s p hk hr hB v hv
  have h₃ := K_nonneg s p (Lp.memLp v) hk.le hB
  unfold block
  linarith only [h₁,h₂,h₃,mul_nonneg (ratioK_pos s).le h₃]

theorem Mode.bounds (hm : Mode ν q k B a x y) (s : Scales q R ε)
    (p : Profile ε ν) (hk : 0 < k) (hB : 0 ≤ B) (ha : 0 < a) (hx : ⟪e ν,x⟫_ℝ = 1) :
    ‖x‖ ^ 2 ≤ 2 ∧ a ≤ Khi q k B * ⟪x,y⟫_ℝ ∧ ‖y‖ ^ 2 ≤ ratioK q R * ⟪x,y⟫_ℝ ^ 2 ∧
    oddLow q R * (k * ‖y‖) ^ 2 ≤ 4 * d q ∧ a * ‖y‖ ≤ 4 * d q * √(ratioK q R) := by
  have he : x ≠ 0 := by intro h; simp [h] at hx
  have hr := ((mode_in_band s p hk hB ha he hm).trans (kc_lt s p hB)).le
  have hl := hm.level s p ha hx
  have hy := hm.positive_pair s p hk hB ha he
  have h₁ := (hl.variance s p hk hr hB).2.1
  have h₂ := hl.response.lower s p hk hB hx
  rw [real_inner_smul_right,mul_left_comm,← div_eq_inv_mul,one_le_div ha] at h₂
  have h₃ := hl.response.rigidity s p hk hr hB hx
  rw [real_inner_smul_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr ha).le,
    mul_pow,mul_pow,mul_left_comm (ratioK q R)] at h₃
  have h₄ := le_of_mul_le_mul_left h₃ (sq_pos_of_pos (inv_pos.mpr ha))
  have h₅ : a * ⟪x,y⟫_ℝ ≤ 4 * d q := by
    have h := D_lower s p (Lp.memLp x) hk.le hB
    rw [mass_space,← D_self s p,hm.2,real_inner_comm x y] at h
    linarith only [h,mul_nonneg hB (sq_nonneg ‖x‖),
      mul_le_mul_of_nonneg_left h₁ (d_pos s.exponent).le]
  refine ⟨h₁,h₂,h₄,?_,?_⟩
  · have h := K_coercive s p (Lp.memLp y) ⟨hk.le,hr⟩ hB
    rw [mass_space,← K_self s p,hm.1,Klo] at h
    linarith only [h,h₅,mul_nonneg hB (sq_nonneg ‖y‖)]
  · have h := sqrt_le_sqrt h₄
    rw [sqrt_sq (norm_nonneg y),sqrt_mul (ratioK_pos s).le,sqrt_sq hy.le] at h
    linarith only [mul_le_mul_of_nonneg_left h ha.le,
      mul_le_mul_of_nonneg_right h₅ (sqrt_nonneg (ratioK q R))]

end GsqgSingular.Band
