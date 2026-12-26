/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.MonotoneBand
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section

/-!
# Strict positivity and strict parameter dependence

On the positive strip x ↦ x² is injective. Polynomials in x² therefore
test every continuous function. This separates signed inputs using only
the even Gaussian moments or only the odd ones.
-/

noncomputable section
open Set MeasureTheory Real Filter
namespace GsqgSingular.Band

variable {q R ε u k h η b B : ℝ} {ν : Measure ℝ} {f : ℝ → ℝ}

private theorem vanish_of_poly (s : Scales q R ε) (p : Profile ε ν) (hf : Integrable f ν)
    (ht : ∀ P : Polynomial ℝ, Integrable (fun x => P.eval (x ^ 2) * f x) ν ∧
      ∫ x, P.eval (x ^ 2) * f x ∂ν = 0) : ∀ᵐ x ∂ν, f x = 0 := by
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable
  intro g hg hg'
  have hi := hf.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hg.continuous hg'
  simp only [smul_eq_mul] at hi ⊢
  let M := ∫ x, |f x| ∂ν
  have hm : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  let A := ∫ x, g x * f x ∂ν
  by_contra hn
  have ha : 0 < |A| := abs_pos.mpr hn
  let δ := |A| / (M + 1)
  have hδ : 0 < δ := div_pos ha (by positivity)
  obtain ⟨P,hP⟩ := exists_polynomial_near_of_continuousOn 0 4
    (fun t => g (√t)) (hg.continuous.comp continuous_sqrt).continuousOn δ hδ
  have he : |A| ≤ δ * M := by
    have hd : ∀ᵐ x ∂ν, ‖g x * f x - P.eval (x ^ 2) * f x‖ ≤ δ * |f x| := by
      filter_upwards [p.strip] with x hx
      have hx' := s.point hx
      have hx0 : 0 ≤ x := by linarith [hx'.1]
      have hx2 : x ^ 2 ≤ 4 := by nlinarith [hx'.2]
      have h := hP _ ⟨sq_nonneg x,hx2⟩
      rw [sqrt_sq hx0, abs_sub_comm] at h
      rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right h.le (abs_nonneg _)
    have hb := norm_integral_le_of_norm_le (hf.abs.const_mul δ) hd
    rw [Real.norm_eq_abs, integral_sub hi (ht P).1, (ht P).2, sub_zero, integral_const_mul] at hb
    exact hb
  have he' : δ * (M + 1) = |A| := div_mul_cancel₀ _ (by positivity)
  linarith

variable [IsProbabilityMeasure ν]

private theorem vanish_of_moments (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν)
    (hu : 0 < u) (j : ℕ) (hm : ∀ n : ℕ, ∫ x, gaussMoment u (2 * n + j) f x ∂ν = 0) :
    ∀ᵐ x ∂ν, f x = 0 := by
  have hz : ∀ᵐ x ∂ν, gaussMoment u j f x = 0 := by
    refine vanish_of_poly s p (gaussMoment_integrable s p hf hu j) ?_
    intro P
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ =>
      simp_rw [Polynomial.eval_add, add_mul]
      exact ⟨hP.1.add hQ.1, by rw [integral_add hP.1 hQ.1, hP.2, hQ.2, add_zero]⟩
    | monomial n c =>
      have he (x : ℝ) : (Polynomial.monomial n c).eval (x ^ 2) * gaussMoment u j f x =
          c * gaussMoment u (2 * n + j) f x := by
        rw [Polynomial.eval_monomial, gaussMoment, gaussMoment, pow_add, pow_mul]
        ring
      simp_rw [he]
      exact ⟨(gaussMoment_integrable s p hf hu _).const_mul c, by
        rw [integral_const_mul, hm, mul_zero]⟩
  filter_upwards [hz, p.strip] with x hx hx'
  have hx0 : 0 < x := by linarith [(s.point hx').1]
  unfold gaussMoment at hx
  exact (mul_eq_zero.mp hx).resolve_left (by positivity)

private theorem gaussCoef_parity (hu : 0 < u) (hη : η ∈ Icc (0:ℝ) 2) :
    ∃ j : ℕ, ∀ n : ℕ, 0 < gaussCoef u η (2 * n + j) := by
  rcases hη.1.eq_or_lt with he | he
  · refine ⟨1,fun n => ?_⟩
    have hc : 0 < 1 + (η - 1) * (-1 : ℝ) ^ (2 * n + 1) := by
      rw [pow_add, pow_mul, ← he]
      norm_num
    unfold gaussCoef
    positivity
  · refine ⟨0,fun n => ?_⟩
    have hc : 0 < 1 + (η - 1) * (-1 : ℝ) ^ (2 * n + 0) := by
      rw [pow_add, pow_mul]
      norm_num
      linarith
    unfold gaussCoef
    positivity

theorem gaussForm_pos (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν)
    (hu : 0 < u) (hη : η ∈ Icc (0:ℝ) 2) (hm : 0 < mass ν f) :
    0 < gaussForm ν u η f := by
  by_contra! hn
  obtain ⟨j,hj⟩ := gaussCoef_parity hu hη
  have hs := gaussForm_hasSum s p hf hu hη
  have hz : ∀ᵐ x ∂ν, f x = 0 := by
    refine vanish_of_moments s p hf hu j fun n => ?_
    have h := hs.summable.le_tsum (2 * n + j)
      (fun l _ => mul_nonneg (gaussCoef_nonneg hu hη l) (sq_nonneg _))
    rw [hs.tsum_eq] at h
    by_contra hne
    exact (mul_pos (hj n) (sq_pos_of_ne_zero hne)).not_ge (h.trans hn)
  apply hm.ne'
  exact integral_eq_zero_of_ae (hz.mono fun x hx => by simp [hx])

theorem form_strict_frequency (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν)
    (hη : η ∈ Icc (0:ℝ) 2) (hk : 0 ≤ k) (hkh : k < h) (B : ℝ) (hm : 0 < mass ν f) :
    form ν q k B η f < form ν q h B η f := by
  rw [← sub_pos, form_step_integral s p hf hη]
  refine mul_pos (pref_pos s.exponent) ?_
  have hpos (u : ℝ) (hu : 0 < u) :
      0 < heat q 0 u * (damp k u - damp h u) * gaussForm ν u η f := by
    refine mul_pos (mul_pos (heat_pos hu) (sub_pos.mpr ?_)) (gaussForm_pos s p hf hu hη hm)
    exact exp_lt_exp.mpr (neg_lt_neg (div_lt_div_of_pos_right
      (pow_lt_pow_left₀ hkh hk (by decide : 2 ≠ 0)) (by positivity)))
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => (hpos u hu).le)
    (form_step_integrable s.exponent hf hη k h),
    inter_eq_right.mpr (show Ioi (0:ℝ) ⊆ Function.support
      (fun u => heat q 0 u * (damp k u - damp h u) * gaussForm ν u η f) from
        fun u hu => (hpos u hu).ne'), volume_Ioi]
  exact ENNReal.zero_lt_top

omit [IsProbabilityMeasure ν] in
theorem form_strict_shear (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν)
    (k η : ℝ) (hb : b < B) (hm : 0 < mass ν f) :
    form ν q k b η f < form ν q k B η f := by
  have hy := lt_of_lt_of_le (mul_pos (by norm_num : (0:ℝ) < 3 / 4) hm) (Y_bounds s p hf).1
  unfold form
  linarith only [mul_lt_mul_of_pos_right hb hy]

end GsqgSingular.Band
