/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.MonotoneBandNorm
public import GsqgSingular.BandAction
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

/-!
# Frequency-weighted operator differences

Convexity of the heat damping in the square of the frequency gives
a relative difference bound. The Schur estimate supplies a single
constant for all frequencies, including zero.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace
namespace GsqgSingular.Band

variable {q R ε k h B b η u : ℝ} {ν : Measure ℝ} {f : ℝ → ℝ}

theorem damp_relative (hk : 0 ≤ k) (hkh : k ≤ h) (hu : 0 < u) :
    h * (damp k u - damp h u) ≤ 2 * (h - k) * (damp 0 u - damp h u) := by
  rw [damp_zero]
  obtain rfl | hkh := hkh.eq_or_lt
  · simp
  have hh := hk.trans_lt hkh
  let c := k ^ 2 / h ^ 2
  have hc : 0 ≤ c := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hc' : c ≤ 1 := (div_le_one (sq_pos_of_pos hh)).mpr (pow_le_pow_left₀ hk hkh.le _)
  have hcv := convexOn_exp.2 (mem_univ (-(h ^ 2 / (4 * u)))) (mem_univ 0)
    hc (sub_nonneg.mpr hc') (by ring)
  have he : c * -(h ^ 2 / (4 * u)) = -(k ^ 2 / (4 * u)) := by
    unfold c
    field_simp
  simp only [smul_eq_mul, he, mul_zero, add_zero, exp_zero, mul_one] at hcv
  have hd : damp k u - damp h u ≤ (1 - c) * (1 - damp h u) := by
    unfold damp
    linarith only [hcv]
  have hr : h * (1 - c) ≤ 2 * (h - k) := by
    have he' : h * (1 - c) * h = h ^ 2 - k ^ 2 := by
      unfold c
      field_simp
    apply le_of_mul_le_mul_right _ hh
    linarith only [he', sq_nonneg (h-k)]
  refine (mul_le_mul_of_nonneg_left hd hh.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr (damp_le_one _ hu))

variable [IsProbabilityMeasure ν]

theorem form_frequency_relative (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν)
    (hη : η ∈ Icc (0:ℝ) 2) (hk : 0 ≤ k) (hkh : k ≤ h) (B : ℝ) :
    h * (form ν q h B η f - form ν q k B η f) ≤
      2 * (h - k) * (form ν q h B η f - form ν q 0 B η f) := by
  rw [form_step_integral s p hf hη, form_step_integral s p hf hη,
    mul_left_comm h (pref q), mul_left_comm (2 * (h - k)) (pref q)]
  apply mul_le_mul_of_nonneg_left _ (pref_pos s.exponent).le
  rw [← integral_const_mul, ← integral_const_mul]
  refine setIntegral_mono_on ((form_step_integrable s.exponent hf hη k h).const_mul h)
    ((form_step_integrable s.exponent hf hη 0 h).const_mul _) measurableSet_Ioi fun u hu => ?_
  rw [← mul_assoc h, ← mul_assoc (2 * (h-k)), mul_left_comm h (heat q 0 u),
    mul_left_comm (2 * (h-k)) (heat q 0 u)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (damp_relative hk hkh hu) (heat_pos hu).le)
    (gaussForm_nonneg s p hf hu hη)

private theorem schur_av (s : Scales q R ε) (p : Profile ε ν) :
    ∃ M : ℝ, 0 < M ∧ ∀ f : ℝ → ℝ, MemLp f 2 ν →
      Integrable (fun w => (base q (a w) + d q) * av f w) (ν.prod ν) ∧
      (∫ w, (base q (a w) + d q) * av f w ∂ν.prod ν) ≤ M * mass ν f := by
  obtain ⟨C,hC⟩ := row_bound s p
  refine ⟨|C| + d q, add_pos_of_nonneg_of_pos (abs_nonneg _) (d_pos s.exponent),
    fun f hf => ?_⟩
  let F (w : ℝ × ℝ) := base q (a w) * f w.1 ^ 2
  have hi : Integrable F (ν.prod ν) := weighted_fst s p hf
  have hj : Integrable (fun w => F w.swap) (ν.prod ν) := hi.swap
  have hb : ∫ w, F w ∂ν.prod ν ≤ |C| * mass ν f := by
    rw [integral_prod F hi, mass, ← integral_const_mul]
    refine integral_mono_ae hi.integral_prod_left (hf.integrable_sq.const_mul _) ?_
    filter_upwards [p.strip] with y hy
    change (∫ z, base q |y-z| * f y ^ 2 ∂ν) ≤ |C| * f y ^ 2
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right ((hC y hy).2.trans (le_abs_self C)) (sq_nonneg _)
  have he (w : ℝ × ℝ) : (base q (a w) + d q) * av f w =
      (F w + F w.swap) / 2 + d q * av f w := by
    have ha : a w.swap = a w := abs_sub_comm _ _
    unfold F av
    rw [ha]
    simp only [Prod.fst_swap]
    ring
  simp_rw [he]
  have ha : Integrable (fun w => (F w + F w.swap) / 2) (ν.prod ν) :=
    (hi.add hj).div_const 2
  have hd := (av_integrable hf).const_mul (d q)
  refine ⟨ha.add hd, ?_⟩
  rw [integral_add ha hd, integral_div, integral_add hi hj, integral_prod_swap,
    integral_const_mul, integral_av hf]
  linarith only [hb]

private theorem pair_change_le (s : Scales q R ε) (hη : η ∈ Icc (0:ℝ) 2)
    (k : ℝ) (f : ℝ → ℝ) {w : ℝ × ℝ} (ha : 0 < a w) (hr : 1 ≤ r w) :
    pair q k η f w - pair q 0 η f w ≤ (base q (a w) + d q) * av f w := by
  have h₁ := L_le_base s.exponent k ha
  have h₂ := (L_le_base s.exponent k (zero_lt_one.trans_le hr)).trans
    (base_upper s.exponent hr)
  have hu : |L q k (a w) + (η - 1) * L q k (r w)| ≤ base q (a w) + d q := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (L_nonneg s.exponent k (a w)),
      abs_of_nonneg (L_nonneg s.exponent k (r w))]
    exact add_le_add h₁ ((mul_le_of_le_one_left (L_nonneg s.exponent k (r w))
      (reflection_factor hη)).trans h₂)
  have hv : |cross f w| ≤ av f w := by
    rw [abs_le]
    unfold cross av
    constructor <;> nlinarith [sq_nonneg (f w.1 + f w.2), sq_nonneg (f w.1 - f w.2)]
  have he : pair q k η f w - pair q 0 η f w =
      (L q k (a w) + (η - 1) * L q k (r w)) * cross f w := by
    simp only [pair, gain, L_zero]
    ring
  rw [he]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)

/-- A frequency-independent bound in the order of quadratic forms. -/
theorem form_uniform_increment (s : Scales q R ε) (p : Profile ε ν) :
    ∃ M : ℝ, 0 < M ∧ ∀ η ∈ Icc (0:ℝ) 2, ∀ k B : ℝ, ∀ f : ℝ → ℝ, MemLp f 2 ν →
      form ν q k B η f - form ν q 0 B η f ≤ M * mass ν f := by
  obtain ⟨M,hM,h⟩ := schur_av s p
  refine ⟨M,hM,fun η hη k B f hf => ?_⟩
  rw [form, form, add_sub_add_left_eq_sub, ← integral_sub
    (pair_integrable s p hf k η) (pair_integrable s p hf 0 η)]
  refine le_trans (integral_mono_ae ((pair_integrable s p hf k η).sub
    (pair_integrable s p hf 0 η)) (h f hf).1 ?_) (h f hf).2
  filter_upwards [p.separated,p.pairs] with w hw hw'
  exact pair_change_le s hη k f (abs_pos.mpr (sub_ne_zero.mpr hw)) (s.geom hw').2.2.1

theorem symmetric_diagonal_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) (hs : ∀ x y, ⟪T x,y⟫_ℝ = ⟪T y,x⟫_ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ x, |⟪x,T x⟫_ℝ| ≤ C * ‖x‖ ^ 2) : ‖T‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_of_re_inner_le hC fun x y hx hy => ?_
  change ⟪T x,y⟫_ℝ ≤ C
  have h₁ := (abs_le.mp (hd (x + y))).2
  have h₂ := (abs_le.mp (hd (x - y))).1
  rw [real_inner_comm, map_add, inner_add_left, inner_add_right, inner_add_right, hs y x] at h₁
  rw [real_inner_comm, map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hs y x] at h₂
  have hp := congrArg (fun z => C * z) (parallelogram_law_with_norm ℝ x y)
  rw [hx,hy] at hp
  linarith only [h₁,h₂,hp]

/-- Multiplying a frequency increment by the larger frequency absorbs
both the singular slope at zero and the factor from scaling a harmonic. -/
theorem formOp_relative (s : Scales q R ε) (p : Profile ε ν) :
    ∃ M : ℝ, 0 < M ∧ ∀ η ∈ Icc (0:ℝ) 2, ∀ k h B : ℝ, 0 ≤ k → k ≤ h →
      h * ‖formOp s p h B η - formOp s p k B η‖ ≤ M * (h - k) := by
  obtain ⟨M,hM,hi⟩ := form_uniform_increment s p
  refine ⟨2 * M, by positivity, fun η hη k h B hk hkh => ?_⟩
  have hh := hk.trans hkh
  rw [show h * ‖formOp s p h B η - formOp s p k B η‖ =
      ‖h • (formOp s p h B η - formOp s p k B η)‖ by rw [norm_smul, norm_of_nonneg hh]]
  refine symmetric_diagonal_norm _ ?_ (mul_nonneg (by positivity) (sub_nonneg.mpr hkh)) ?_
  · intro x y
    change ⟪h • (formOp s p h B η x - formOp s p k B η x),y⟫_ℝ =
      ⟪h • (formOp s p h B η y - formOp s p k B η y),x⟫_ℝ
    simp only [real_inner_smul_left, inner_sub_left, formOp_inner]
    rw [show weak ν q h B η x y = weak ν q h B η y x from Hilbert.polar_symm _ x y,
      show weak ν q k B η x y = weak ν q k B η y x from Hilbert.polar_symm _ x y]
  · intro x
    change |⟪x,h • (formOp s p h B η x - formOp s p k B η x)⟫_ℝ| ≤ _
    rw [real_inner_smul_right, inner_sub_right, formOp_self, formOp_self, abs_of_nonneg
      (mul_nonneg hh (sub_nonneg.mpr (form_mono_frequency s p (Lp.memLp x) hη hk hkh B)))]
    refine (form_frequency_relative s p (Lp.memLp x) hη hk hkh B).trans ?_
    have hu := mul_le_mul_of_nonneg_left (hi η hη h B x (Lp.memLp x))
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sub_nonneg.mpr hkh))
    rw [mass_space] at hu
    linarith only [hu]

private theorem zero_frequency_bound (s : Scales q R ε) (p : Profile ε ν)
    (hη : η ∈ Icc (0:ℝ) 2) (B : ℝ) :
    ‖formOp s p 0 B η‖ ≤ ‖formOp s p 0 0 η‖ + 5 / 4 * |B| := by
  have ht := formOp_change_bound s p hη (le_refl (0:ℝ)) le_rfl 0 B
  simp only [sub_self, abs_zero, mul_zero, zero_add, sub_zero] at ht
  linarith only [ht, norm_sub_norm_le (formOp s p 0 B η) (formOp s p 0 0 η)]

theorem formOp_uniform (s : Scales q R ε) (p : Profile ε ν) (hη : η ∈ Icc (0:ℝ) 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ k B : ℝ, 0 ≤ k → ‖formOp s p k B η‖ ≤ C + 5 / 4 * |B| := by
  obtain ⟨M,hM,hi⟩ := formOp_relative s p
  refine ⟨M + ‖formOp s p 0 0 η‖, by positivity, fun k B hk => ?_⟩
  have he : ‖formOp s p k B η - formOp s p 0 B η‖ ≤ M := by
    obtain rfl | hk := hk.eq_or_lt
    · simpa only [sub_self, norm_zero] using hM.le
    apply le_of_mul_le_mul_left _ hk
    simpa only [sub_zero, mul_comm M] using hi η hη 0 k B le_rfl hk.le
  linarith only [he, zero_frequency_bound s p hη B,
    norm_sub_norm_le (formOp s p k B η) (formOp s p 0 B η)]

/-- A uniform Lipschitz estimate in frequency for k times the frozen
operator. The proof works directly on finite differences. -/
theorem formOp_flux_lip (s : Scales q R ε) (p : Profile ε ν) (hη : η ∈ Icc (0:ℝ) 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ k h B : ℝ, 0 ≤ k → 0 ≤ h →
      ‖h • formOp s p h B η - k • formOp s p k B η‖ ≤ (C + 5 / 4 * |B|) * |h - k| := by
  obtain ⟨M,hM,hi⟩ := formOp_relative s p
  obtain ⟨N,hN,hj⟩ := formOp_uniform s p hη
  have h₁ (k h B : ℝ) (hk : 0 ≤ k) (hkh : k ≤ h) :
      ‖h • formOp s p h B η - k • formOp s p k B η‖ ≤
        (M + N + 5 / 4 * |B|) * |h - k| := by
    have hh := hk.trans hkh
    have he : h • formOp s p h B η - k • formOp s p k B η =
        h • (formOp s p h B η - formOp s p k B η) + (h - k) • formOp s p k B η := by
      have hz : (h-k) • formOp s p k B η =
          h • formOp s p k B η - k • formOp s p k B η :=
        _root_.sub_smul h k (formOp s p k B η)
      rw [smul_sub, hz, sub_add_sub_cancel]
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_of_nonneg hh, norm_of_nonneg (sub_nonneg.mpr hkh),
      abs_of_nonneg (sub_nonneg.mpr hkh)]
    linarith only [hi η hη k h B hk hkh, mul_le_mul_of_nonneg_left (hj k B hk)
      (sub_nonneg.mpr hkh)]
  refine ⟨M + N, by positivity, fun k h B hk hh => ?_⟩
  rcases le_total k h with hkh | hhk
  · exact h₁ k h B hk hkh
  · rw [norm_sub_rev, abs_sub_comm]
    exact h₁ h k B hh hhk

/-- For a frequency scaled by an arbitrary nonnegative harmonic, the
perturbation is linear in that harmonic, in the shear and in the scale
difference. -/
theorem formOp_harmonic_bound (s : Scales q R ε) (p : Profile ε ν)
    (hη : η ∈ Icc (0:ℝ) 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ k l m B : ℝ, 0 ≤ k → 0 ≤ l → 0 ≤ m →
      ‖(m*k) • formOp s p (m*k) B η - (l*k) • formOp s p (l*k) 0 η‖ ≤
        k * (C * |m-l| + 5 / 4 * m * |B|) := by
  obtain ⟨C,hC,hf⟩ := formOp_flux_lip s p hη
  refine ⟨C,hC,fun k l m B hk hl hm => ?_⟩
  have h₀ := mul_nonneg hm hk
  have hu := formOp_change_bound s p hη h₀ h₀ 0 B
  simp only [sub_self, abs_zero, mul_zero, zero_add, sub_zero] at hu
  have hv := hf (l*k) (m*k) 0 (mul_nonneg hl hk) h₀
  rw [abs_zero, mul_zero, add_zero, ← sub_mul, abs_mul, abs_of_nonneg hk] at hv
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((m*k) • formOp s p (m*k) 0 η) _).trans ?_
  have he : (m*k) • (formOp s p (m*k) B η - formOp s p (m*k) 0 η) =
      (m*k) • formOp s p (m*k) B η - (m*k) • formOp s p (m*k) 0 η :=
    _root_.smul_sub (m*k) _ _
  rw [← he, norm_smul, norm_of_nonneg h₀]
  linarith only [mul_le_mul_of_nonneg_left hu h₀, hv]

end GsqgSingular.Band
