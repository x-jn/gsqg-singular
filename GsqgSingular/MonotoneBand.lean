/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.MonotoneBandGauss

@[expose] public section

/-!
# Monotonicity of the frozen forms for signed inputs

The heat integral is taken on a frequency difference. Its absolute
majorant remains integrable even when the first frequency is zero and
the two strip coordinates coincide.
-/

noncomputable section
open Set MeasureTheory Real Filter
namespace GsqgSingular.Band

variable {q R ε k h B b η : ℝ} {ν : Measure ℝ} {f : ℝ → ℝ}

private def gaussStep (q k h η : ℝ) (f : ℝ → ℝ) (w : ℝ × ℝ) (u : ℝ) :=
  heat q 0 u * (damp k u - damp h u) * (reflectedGauss u η w * cross f w)

private theorem pair_step (hq : q ∈ Ioo (0:ℝ) 1) (k h η : ℝ) (f : ℝ → ℝ)
    (w : ℝ × ℝ) :
    pair q h η f w - pair q k η f w =
      pref q * ∫ u in Ioi 0, gaussStep q k h η f w u := by
  have hi := L_diff_integrable hq k h (a w)
  have hj := (L_diff_integrable hq k h (r w)).const_mul (η - 1)
  have he (u : ℝ) : gaussStep q k h η f w u =
      (heat q (a w) u * (damp k u - damp h u) +
       (η - 1) * (heat q (r w) u * (damp k u - damp h u))) * cross f w := by
    simp only [gaussStep, reflectedGauss, heat, zero_pow (by decide : 2 ≠ 0),
      zero_mul, neg_zero, exp_zero]
    ring
  simp_rw [he]
  rw [integral_mul_const, integral_add hi hj, integral_const_mul,
    ← mul_assoc (pref q), mul_add (pref q), mul_left_comm (pref q) (η - 1),
    ← L_diff hq, ← L_diff hq]
  unfold pair gain
  ring

variable [IsProbabilityMeasure ν]

private theorem gaussStep_integrable (hq : q ∈ Ioo (0:ℝ) 1) (hf : MemLp f 2 ν)
    (hη : η ∈ Icc (0:ℝ) 2) (k h : ℝ) :
    Integrable (Function.uncurry (gaussStep q k h η f))
      ((ν.prod ν).prod (volume.restrict (Ioi (0:ℝ)))) := by
  have hc := cross_integrable hf
  have ht := L_diff_integrable hq k h 0
  have hg : Measurable (fun z : (ℝ × ℝ) × ℝ => reflectedGauss z.2 η z.1) := by
    unfold reflectedGauss a r
    fun_prop
  refine ((hc.norm.mul_prod ht.norm).const_mul 2).mono'
    (ht.1.comp_snd.mul (hg.aestronglyMeasurable.mul hc.1.comp_fst)) ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem measurableSet_Ioi)] with z hz
  dsimp only [Function.uncurry, gaussStep]
  rw [norm_mul, norm_mul (reflectedGauss z.2 η z.1) (cross f z.1)]
  have hb := reflectedGauss_bound (mem_Ioi.mp hz) hη z.1
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hb (norm_nonneg (cross f z.1)))
    (norm_nonneg (heat q 0 z.2 * (damp k z.2 - damp h z.2)))).trans_eq ?_
  ring

theorem form_step_integrable (hq : q ∈ Ioo (0:ℝ) 1) (hf : MemLp f 2 ν)
    (hη : η ∈ Icc (0:ℝ) 2) (k h : ℝ) :
    IntegrableOn (fun u => heat q 0 u * (damp k u - damp h u) * gaussForm ν u η f)
      (Ioi (0:ℝ)) := by
  refine (gaussStep_integrable hq hf hη k h).integral_prod_right.congr ?_
  refine Eventually.of_forall fun u => ?_
  change (∫ w, gaussStep q k h η f w u ∂ν.prod ν) = _
  unfold gaussStep gaussForm
  rw [integral_const_mul]

theorem form_step_integral (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν)
    (hη : η ∈ Icc (0:ℝ) 2) (k h B : ℝ) :
    form ν q h B η f - form ν q k B η f =
      pref q * ∫ u in Ioi 0, heat q 0 u * (damp k u - damp h u) * gaussForm ν u η f := by
  rw [form, form, add_sub_add_left_eq_sub, ← integral_sub (pair_integrable s p hf h η)
    (pair_integrable s p hf k η)]
  simp_rw [pair_step s.exponent k h η f]
  rw [integral_const_mul, integral_integral_swap (gaussStep_integrable s.exponent hf hη k h)]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ => integral_const_mul _ _

theorem form_mono_frequency (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν)
    (hη : η ∈ Icc (0:ℝ) 2) (hk : 0 ≤ k) (hkh : k ≤ h) (B : ℝ) :
    form ν q k B η f ≤ form ν q h B η f := by
  rw [← sub_nonneg, form_step_integral s p hf hη]
  refine mul_nonneg (pref_pos s.exponent).le (setIntegral_nonneg measurableSet_Ioi ?_)
  intro u hu
  exact mul_nonneg (mul_nonneg (heat_pos hu).le (sub_nonneg.mpr (damp_anti hk hkh hu)))
    (gaussForm_nonneg s p hf hu hη)

/-- A decreasing frequency and shear give a quantitative form decrease.
The gain from the shear is uniform in the input and in both frequencies. -/
theorem form_step (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν)
    (hη : η ∈ Icc (0:ℝ) 2) (hk : 0 ≤ k) (hkh : k ≤ h) (hb : b ≤ B) :
    form ν q k b η f - form ν q h B η f ≤ -(3 / 4 * (B - b)) * mass ν f := by
  have hx := form_mono_frequency s p hf hη hk hkh b
  have hy := mul_le_mul_of_nonneg_left (Y_bounds s p hf).1 (sub_nonneg.mpr hb)
  unfold form at hx ⊢
  linarith only [hx,hy]

theorem D_mono_frequency (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν)
    (hk : 0 ≤ k) (hkh : k ≤ h) (B : ℝ) :
    D ν q k B f ≤ D ν q h B f :=
  form_mono_frequency s p hf ⟨by norm_num, le_rfl⟩ hk hkh B

theorem K_mono_frequency (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν)
    (hk : 0 ≤ k) (hkh : k ≤ h) (B : ℝ) :
    K ν q k B f ≤ K ν q h B f :=
  form_mono_frequency s p hf ⟨le_rfl, by norm_num⟩ hk hkh B

end GsqgSingular.Band
