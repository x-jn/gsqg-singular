/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.MonotoneBandKernelAction
public import GsqgSingular.BandNormalization

@[expose] public section

/-!
# Derivative forms on the normalized growing pair

The kernel estimates cost one variance on signed tests. The even gap
absorbs this loss. The odd gap controls the remaining variance by the
normalization, uniformly down to zero frequency.
-/

noncomputable section
open Set MeasureTheory Real
open scoped InnerProductSpace
namespace GsqgSingular.Band

variable {q R ε k B t η c C : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
  {x y : Space ν}

theorem formOp_deriv_quadratic (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hη : η ∈ Icc (0:ℝ) 2) (B : ℝ) (f : Space ν)
    (hb : ∀ w : ℝ × ℝ, w.1 ∈ I ε ∧ w.2 ∈ I ε → gainRate q k η w ∈ Icc c C) :
    c * ‖f‖ ^ 2 - C * variance ν f ≤ ⟪f,deriv (fun h => formOp s p h B η) k f⟫_ℝ ∧
    ⟪f,deriv (fun h => formOp s p h B η) k f⟫_ℝ ≤ C * ‖f‖ ^ 2 := by
  have hf := Lp.memLp f
  have hi := (powerPair_integral_deriv s p hk hη hf hf B).1
  have ha := (av_integrable hf).const_mul c
  have hd := (dif_integrable hf).const_mul C
  have hu := (av_integrable hf).const_mul C
  have he (w : ℝ × ℝ) : f w.1 * f w.2 = av f w - dif f w := by
    rw [dif_eq,sub_sub_cancel]
    rfl
  have hl := integral_mono_ae (ha.sub hd) hi (by
    filter_upwards [p.pairs] with w hw
    rw [he,mul_sub]
    exact sub_le_sub (mul_le_mul_of_nonneg_right (hb w hw).1 (av_nonneg f w))
      (mul_le_mul_of_nonneg_right (hb w hw).2 (dif_nonneg f w)))
  have hr := integral_mono_ae hi hu (by
    filter_upwards [p.pairs] with w hw
    rw [he,mul_sub]
    exact (sub_le_self _ (mul_nonneg (gainRate_bounds s hk hη hw).1
      (dif_nonneg f w))).trans (mul_le_mul_of_nonneg_right (hb w hw).2 (av_nonneg f w)))
  simp only [Pi.sub_apply] at hl
  rw [integral_sub ha hd,integral_const_mul,integral_const_mul,integral_av hf,integral_dif hf,
    mass_space] at hl
  rw [integral_const_mul,integral_av hf,mass_space] at hr
  rw [real_inner_comm,formOp_deriv_kernel s p hk hη]
  exact ⟨hl,hr⟩

theorem Normalized.variance_D (hn : Normalized ν q k B t x y) (s : Scales q R ε)
    (p : Profile ε ν) (hk : 0 < k) (hr : k ≤ R) (hB : 0 ≤ B) :
    2 * L q 1 0 * variance ν x ≤ slope q R * ‖x‖ ^ 2 := by
  have h := D_gap s p (Lp.memLp x) ⟨hk.le,hr⟩ hB
  rw [← D_self s p,hn.eqn,real_inner_comm x y,hn.pair,mass_space] at h
  have h₁ : gap q R * variance ν x ≤ 2 * d q * ‖x‖ ^ 2 := by
    linarith only [h,hn.nonneg,mul_nonneg hB (sq_nonneg ‖x‖)]
  have hd := d_pos s.exponent
  have hL := L_nonneg s.exponent R 0
  have hM := mul_nonneg (slope_pos s.exponent R).le (rpow_nonneg s.Rpos.le q)
  have hg : 2 * L q 1 0 * (2 * d q) ≤ gap q R * slope q R :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith only [hd,hL,hM])
      (by have := L_nonneg s.exponent 1 0; positivity)) (gap_slope s.exponent R)
  apply le_of_mul_le_mul_left _ s.gap_pos
  linarith only [mul_le_mul_of_nonneg_right hg (sq_nonneg ‖x‖),
    mul_le_mul_of_nonneg_left h₁ (L_nonneg s.exponent 1 0)]

theorem Normalized.variance_K (hn : Normalized ν q k B t x y) (s : Scales q R ε)
    (p : Profile ε ν) (hk : 0 < k) (hr : k ≤ R) (hB : 0 ≤ B) :
    gap q R * variance ν y ≤ 1 := by
  have h := K_gap s p (Lp.memLp y) ⟨hk.le,hr⟩ hB
  rw [hn.response.self s p,hn.pair,mass_space] at h
  exact (le_add_of_nonneg_right (mul_nonneg (Klo_pos s hk hB).le (sq_nonneg _))).trans h

theorem Normalized.deriv_D (hn : Normalized ν q k B t x y) (s : Scales q R ε)
    (p : Profile ε ν) (hk : 0 < k) (hr : k ≤ R) (hB : 0 ≤ B) :
    slope q R * (q * k ^ (q-1)) * ‖x‖ ^ 2 ≤ ⟪x,deriv (fun h => formOp s p h B 2) k x⟫_ℝ ∧
    ⟪x,deriv (fun h => formOp s p h B 2) k x⟫_ℝ ≤ 2 * L q 1 0 * (q * k ^ (q-1)) * ‖x‖ ^ 2 := by
  have h := formOp_deriv_quadratic s p hk (show (2:ℝ) ∈ Icc 0 2 by norm_num) B x
    (c := 2 * slope q R * (q * k ^ (q-1))) (C := 2 * L q 1 0 * (q * k ^ (q-1)))
    (fun _ hw => D_deriv_kernel_bounds s hk hr hw)
  refine ⟨?_,h.2⟩
  linarith only [h.1,mul_le_mul_of_nonneg_right (hn.variance_D s p hk hr hB)
    (mul_nonneg s.exponent.1.le (rpow_nonneg hk.le (q-1)))]

theorem Normalized.deriv_K (hn : Normalized ν q k B t x y) (s : Scales q R ε)
    (p : Profile ε ν) (hk : 0 < k) (hr : k ≤ R) (hB : 0 ≤ B) :
    oddLow q R * (2*k) * ‖y‖ ^ 2 - oddHigh q * (2*k) / gap q R ≤
      ⟪y,deriv (fun h => formOp s p h B 0) k y⟫_ℝ ∧
    ⟪y,deriv (fun h => formOp s p h B 0) k y⟫_ℝ ≤ oddHigh q * (2*k) * ‖y‖ ^ 2 := by
  have h := formOp_deriv_quadratic s p hk (show (0:ℝ) ∈ Icc 0 2 by norm_num) B y
    (c := oddLow q R * (2*k)) (C := oddHigh q * (2*k))
    (fun _ hw => K_deriv_kernel_bounds s hk hr hw)
  refine ⟨(sub_le_sub_left ?_ _).trans h.1,h.2⟩
  rw [le_div_iff₀ s.gap_pos]
  linarith only [mul_le_mul_of_nonneg_left (hn.variance_K s p hk hr hB)
    (mul_nonneg (oddHigh_pos s).le hk.le)]

end GsqgSingular.Band
