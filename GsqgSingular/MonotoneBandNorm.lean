/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.MonotoneBand
public import GsqgSingular.BandSpace
public import Mathlib.Analysis.InnerProductSpace.Symmetric

@[expose] public section

/-!
# Operator norm continuity of the frozen forms

The dependence on frequency is Lipschitz in the variable k^q, including
zero. A positive lower bound on k gives a Lipschitz bound in k itself.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace Topology
namespace GsqgSingular.Band

variable {q R ε k h B b η δ : ℝ} {ν : Measure ℝ} {f : ℝ → ℝ}

private theorem rpow_slope (hq : q ∈ Ioo (0:ℝ) 1) (hδ : 0 < δ)
    (hk : δ ≤ k) (hkh : k ≤ h) : h ^ q - k ^ q ≤ δ ^ (q - 1) * (h - k) := by
  have hk' := hδ.trans_le hk
  have hh' := hk'.trans_le hkh
  have he (x : ℝ) (hx : 0 < x) : x ^ (q - 1) * x = x ^ q := by
    rw [rpow_sub_one hx.ne', div_mul_cancel₀ _ hx.ne']
  have hn : q - 1 ≤ 0 := sub_nonpos.mpr hq.2.le
  have hu := mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos hk' hkh hn) hh'.le
  have hv := mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos hδ hk hn) (sub_nonneg.mpr hkh)
  linarith only [hu, hv, he k hk', he h hh']

theorem rpow_lip (hq : q ∈ Ioo (0:ℝ) 1) (hδ : 0 < δ) (hk : δ ≤ k) (hh : δ ≤ h) :
    |h ^ q - k ^ q| ≤ δ ^ (q - 1) * |h - k| := by
  rcases le_total k h with hkh | hhk
  · rw [abs_of_nonneg (sub_nonneg.mpr (rpow_le_rpow (hδ.le.trans hk) hkh hq.1.le)),
      abs_of_nonneg (sub_nonneg.mpr hkh)]
    exact rpow_slope hq hδ hk hkh
  · rw [abs_sub_comm, abs_sub_comm h k,
      abs_of_nonneg (sub_nonneg.mpr (rpow_le_rpow (hδ.le.trans hh) hhk hq.1.le)),
      abs_of_nonneg (sub_nonneg.mpr hhk)]
    exact rpow_slope hq hδ hh hhk

variable [IsProbabilityMeasure ν]

theorem gaussForm_le (hf : MemLp f 2 ν) {u : ℝ} (hu : 0 < u) (hη : η ∈ Icc (0:ℝ) 2) :
    gaussForm ν u η f ≤ 2 * mass ν f := by
  rw [gaussForm, ← integral_av hf, ← integral_const_mul]
  refine integral_mono (gauss_integrable hf hu hη) ((av_integrable hf).const_mul _) fun w => ?_
  have hc : |cross f w| ≤ av f w := by
    rw [abs_le]
    unfold cross av
    constructor <;> nlinarith [sq_nonneg (f w.1 + f w.2), sq_nonneg (f w.1 - f w.2)]
  have hg := reflectedGauss_bound hu hη w
  rw [Real.norm_eq_abs] at hg
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul hg hc (abs_nonneg _) (by norm_num)

private theorem form_frequency_upper (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν)
    (hη : η ∈ Icc (0:ℝ) 2) (hk : 0 ≤ k) (hkh : k ≤ h) (B : ℝ) :
    form ν q h B η f - form ν q k B η f ≤
      2 * L q 1 0 * (h ^ q - k ^ q) * mass ν f := by
  have hl := L_diff_upper s.exponent hk hkh (le_refl (0:ℝ))
  rw [L_diff s.exponent] at hl
  rw [form_step_integral s p hf hη]
  have hi := setIntegral_mono_on (form_step_integrable s.exponent hf hη k h)
    ((L_diff_integrable s.exponent k h 0).mul_const (2 * mass ν f)) measurableSet_Ioi
    (fun u hu => mul_le_mul_of_nonneg_left (gaussForm_le hf hu hη)
      (mul_nonneg (heat_pos hu).le (sub_nonneg.mpr (damp_anti hk hkh hu))))
  rw [integral_mul_const] at hi
  linarith only [mul_le_mul_of_nonneg_left hi (pref_pos s.exponent).le,
    mul_le_mul_of_nonneg_right hl (mass_nonneg ν f)]

theorem form_frequency_bound (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν)
    (hη : η ∈ Icc (0:ℝ) 2) (hk : 0 ≤ k) (hh : 0 ≤ h) (B : ℝ) :
    |form ν q h B η f - form ν q k B η f| ≤
      2 * L q 1 0 * |h ^ q - k ^ q| * mass ν f := by
  rcases le_total k h with hkh | hhk
  · rw [abs_of_nonneg (sub_nonneg.mpr (form_mono_frequency s p hf hη hk hkh B)),
      abs_of_nonneg (sub_nonneg.mpr (rpow_le_rpow hk hkh s.exponent.1.le))]
    exact form_frequency_upper s p hf hη hk hkh B
  · rw [abs_sub_comm, abs_sub_comm (h ^ q) (k ^ q),
      abs_of_nonneg (sub_nonneg.mpr (form_mono_frequency s p hf hη hh hhk B)),
      abs_of_nonneg (sub_nonneg.mpr (rpow_le_rpow hh hhk s.exponent.1.le))]
    exact form_frequency_upper s p hf hη hh hhk B

theorem form_change_bound (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν)
    (hη : η ∈ Icc (0:ℝ) 2) (hk : 0 ≤ k) (hh : 0 ≤ h) (b B : ℝ) :
    |form ν q h B η f - form ν q k b η f| ≤
      (2 * L q 1 0 * |h ^ q - k ^ q| + 5 / 4 * |B - b|) * mass ν f := by
  refine (abs_sub_le _ (form ν q k B η f) _).trans ?_
  rw [add_mul]
  apply add_le_add (form_frequency_bound s p hf hη hk hh B)
  have hy := Y_bounds s p hf
  have hn := (mul_nonneg (by norm_num : (0:ℝ) ≤ 3/4) (mass_nonneg ν f)).trans hy.1
  rw [form, form, add_sub_add_right_eq_sub, ← sub_mul, abs_mul, abs_of_nonneg hn]
  linarith only [mul_le_mul_of_nonneg_left hy.2 (abs_nonneg (B - b))]

/-- The real self-adjoint operator representing the actual strip form. -/
def formOp (s : Scales q R ε) (p : Profile ε ν) (k B η : ℝ) : Space ν →L[ℝ] Space ν :=
  InnerProductSpace.continuousLinearMapOfBilin (𝕜 := ℝ) (form_bilinear s p k B η).choose

theorem formOp_inner (s : Scales q R ε) (p : Profile ε ν) (k B η : ℝ) (x y : Space ν) :
    ⟪formOp s p k B η x,y⟫_ℝ = weak ν q k B η x y := by
  have ha := (form_bilinear s p k B η).choose_spec
  rw [formOp, InnerProductSpace.continuousLinearMapOfBilin_apply, weak_eq ha.1 ha.2]

theorem formOp_self (s : Scales q R ε) (p : Profile ε ν) (k B η : ℝ) (x : Space ν) :
    ⟪x,formOp s p k B η x⟫_ℝ = form ν q k B η x := by
  rw [real_inner_comm, formOp_inner]
  exact (form_poly s p k B η).polar_self x

theorem formOp_symmetric (s : Scales q R ε) (p : Profile ε ν) (k B η : ℝ) :
    (formOp s p k B η).IsSymmetric := by
  intro x y
  change ⟪formOp s p k B η x,y⟫_ℝ = ⟪x,formOp s p k B η y⟫_ℝ
  rw [← real_inner_comm x (formOp s p k B η y), formOp_inner, formOp_inner]
  exact Hilbert.polar_symm _ x y

theorem formOp_step (s : Scales q R ε) (p : Profile ε ν) (hη : η ∈ Icc (0:ℝ) 2)
    (hk : 0 ≤ k) (hkh : k ≤ h) (hb : b ≤ B) (x : Space ν) :
    ⟪x,formOp s p k b η x⟫_ℝ - ⟪x,formOp s p h B η x⟫_ℝ ≤
      -(3 / 4 * (B - b)) * ‖x‖ ^ 2 := by
  rw [formOp_self, formOp_self, ← mass_space]
  exact form_step s p (Lp.memLp x) hη hk hkh hb

theorem weak_change_bound (s : Scales q R ε) (p : Profile ε ν) (hη : η ∈ Icc (0:ℝ) 2)
    (hk : 0 ≤ k) (hh : 0 ≤ h) (b B : ℝ) (x y : Space ν) :
    ‖weak ν q h B η x y - weak ν q k b η x y‖ ≤
      (2 * L q 1 0 * |h ^ q - k ^ q| + 5 / 4 * |B - b|) * ‖x‖ * ‖y‖ := by
  let Q (z : Space ν) := form ν q h B η z - form ν q k b η z
  have hQ : Hilbert.Poly Q := by
    intro z w t
    have hh' := form_poly s p h B η z w t
    have hk' := form_poly s p k b η z w t
    dsimp only [Q] at hh' hk' ⊢
    rw [hh',hk']
    ring
  have he : weak ν q h B η x y - weak ν q k b η x y = Hilbert.polar Q x y := by
    dsimp only [weak, Hilbert.polar, Q]
    ring
  rw [he]
  refine hQ.polar_bound (fun z => ?_) x y
  rw [← mass_space]
  exact form_change_bound s p (Lp.memLp z) hη hk hh b B

theorem formOp_change_bound (s : Scales q R ε) (p : Profile ε ν) (hη : η ∈ Icc (0:ℝ) 2)
    (hk : 0 ≤ k) (hh : 0 ≤ h) (b B : ℝ) :
    ‖formOp s p h B η - formOp s p k b η‖ ≤
      2 * L q 1 0 * |h ^ q - k ^ q| + 5 / 4 * |B - b| := by
  have hL := L_nonneg s.exponent 1 0
  refine ContinuousLinearMap.opNorm_le_of_re_inner_le (by positivity) fun x y hx hy => ?_
  change ⟪formOp s p h B η x - formOp s p k b η x,y⟫_ℝ ≤ _
  rw [inner_sub_left, formOp_inner, formOp_inner]
  refine (le_abs_self _).trans ?_
  simpa only [Real.norm_eq_abs, hx, hy, mul_one] using weak_change_bound s p hη hk hh b B x y

theorem formOp_lip (s : Scales q R ε) (p : Profile ε ν) (hη : η ∈ Icc (0:ℝ) 2)
    (hδ : 0 < δ) (hk : δ ≤ k) (hh : δ ≤ h) (b B : ℝ) :
    ‖formOp s p h B η - formOp s p k b η‖ ≤
      2 * L q 1 0 * δ ^ (q - 1) * |h - k| + 5 / 4 * |B - b| := by
  refine (formOp_change_bound s p hη (hδ.le.trans hk) (hδ.le.trans hh) b B).trans ?_
  rw [mul_assoc (2 * L q 1 0)]
  exact add_le_add (mul_le_mul_of_nonneg_left (rpow_lip s.exponent hδ hk hh)
    (mul_nonneg (by norm_num) (L_nonneg s.exponent 1 0))) le_rfl

/-- Joint operator-norm continuity, including the zero-frequency endpoint. -/
theorem formOp_continuousOn (s : Scales q R ε) (p : Profile ε ν) (hη : η ∈ Icc (0:ℝ) 2) :
    ContinuousOn (fun z : ℝ × ℝ => formOp s p z.1 z.2 η)
      {z : ℝ × ℝ | 0 ≤ z.1} := by
  let W (z w : ℝ × ℝ) := 2 * L q 1 0 * |w.1 ^ q - z.1 ^ q| + 5 / 4 * |w.2 - z.2|
  intro z hz
  have hw : Continuous (W z) := by
    have hq : Continuous (fun w : ℝ × ℝ => w.1 ^ q) :=
      (continuous_rpow_const s.exponent.1.le).comp continuous_fst
    exact (continuous_const.mul (hq.sub continuous_const).abs).add
      (continuous_const.mul (continuous_snd.sub continuous_const).abs)
  have hlim : Tendsto (W z) (𝓝[{w : ℝ × ℝ | 0 ≤ w.1}] z) (𝓝 0) := by
    have he : W z z = 0 := by simp [W]
    have ht : Tendsto (W z) (𝓝[{w : ℝ × ℝ | 0 ≤ w.1}] z) (𝓝 (W z z)) :=
      hw.continuousWithinAt
    rw [he] at ht
    exact ht
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim)
  filter_upwards [self_mem_nhdsWithin] with w hw'
  exact formOp_change_bound s p hη hz hw' z.2 w.2

variable {a₀ t : ℝ} {κ L₀ S : ℝ → ℝ}

theorem formOp_path (s : Scales q R ε) (p : Profile ε ν) (hη : η ∈ Icc (0:ℝ) 2)
    (hκ : ∀ r ∈ Icc a₀ t, 0 ≤ κ r) (hc : ContinuousOn κ (Icc a₀ t))
    (hs : ContinuousOn S (Icc a₀ t)) :
    ContinuousOn (fun r => formOp s p (κ r) (S r) η) (Icc a₀ t) := by
  have hm : MapsTo (fun r => (κ r, S r)) (Icc a₀ t) {z : ℝ × ℝ | 0 ≤ z.1} :=
    fun r hr => hκ r hr
  have ht := (formOp_continuousOn s p hη).comp' (hc.prodMk hs) hm
  exact ht

/-- The finite-increment hypothesis for a decreasing energy form. -/
theorem formOp_decreasing (s : Scales q R ε) (p : Profile ε ν) (hη : η ∈ Icc (0:ℝ) 2)
    (hκ : ∀ r ∈ Icc a₀ t, 0 ≤ κ r) (hd : AntitoneOn κ (Icc a₀ t)) (hb : 0 ≤ b)
    (hs : ∀ v ∈ Icc a₀ t, ∀ u ∈ Icc a₀ t, v ≤ u → b * (u - v) ≤ 3 / 4 * (S v - S u)) :
    ∀ v ∈ Icc a₀ t, ∀ u ∈ Icc a₀ t, v ≤ u → ∀ x : Space ν,
      ⟪x,formOp s p (κ u) (S u) η x⟫_ℝ - ⟪x,formOp s p (κ v) (S v) η x⟫_ℝ ≤
        -(b * (u - v)) * ‖x‖ ^ 2 := by
  intro v hv u hu hvu x
  have h := hs v hv u hu hvu
  have hsu : S u ≤ S v := by linarith only [h, mul_nonneg hb (sub_nonneg.mpr hvu)]
  exact (formOp_step s p hη (hκ _ hu) (hd hv hu hvu) hsu x).trans
    (mul_le_mul_of_nonneg_right (neg_le_neg h) (sq_nonneg _))

/-- Uniform in the nonnegative harmonic. A shear drop at rate δ gives
the rate δ/2 used in the moving strip estimate. -/
theorem formOp_harmonic_decreasing (s : Scales q R ε) (p : Profile ε ν)
    (hη : η ∈ Icc (0:ℝ) 2) (hk : 0 ≤ k) (hL : ∀ r ∈ Icc a₀ t, 0 ≤ L₀ r)
    (hd : AntitoneOn L₀ (Icc a₀ t)) (hδ : 0 ≤ δ)
    (hs : ∀ v ∈ Icc a₀ t, ∀ u ∈ Icc a₀ t, v ≤ u → δ * (u - v) ≤ S v - S u) :
    ∀ v ∈ Icc a₀ t, ∀ u ∈ Icc a₀ t, v ≤ u → ∀ x : Space ν,
      ⟪x,formOp s p (L₀ u * k) (S u) η x⟫_ℝ - ⟪x,formOp s p (L₀ v * k) (S v) η x⟫_ℝ ≤
        -(δ / 2 * (u - v)) * ‖x‖ ^ 2 := by
  refine formOp_decreasing (κ := fun r => L₀ r * k) (S := S) s p hη
    (fun r hr => mul_nonneg (hL r hr) hk)
    (fun _ hv _ hu hvu => mul_le_mul_of_nonneg_right (hd hv hu hvu) hk)
    (by positivity : 0 ≤ δ / 2) ?_
  intro v hv u hu hvu
  linarith only [hs v hv u hu hvu, mul_nonneg hδ (sub_nonneg.mpr hvu)]

end GsqgSingular.Band
