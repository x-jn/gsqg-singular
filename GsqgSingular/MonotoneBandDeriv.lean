/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.MonotoneBandFlux
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# Operator derivatives at positive frequency

With squared frequency as variable, the heat damping is convex. Thus
the difference of two secant slopes has a fixed sign in the heat
integral. The diagonal scalar loss controls this difference in operator
norm and makes the secants Cauchy.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace Topology
namespace GsqgSingular.Band

variable {q R ε k t x y η : ℝ} {ν : Measure ℝ} {f : ℝ → ℝ}

private def secWeight (q t x u : ℝ) :=
  heat q 0 u * (damp (√t) u - damp (√x) u) / (x - t)

private theorem secWeight_anti (q : ℝ) (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x ≠ t) (hy' : y ≠ t) (hxy : x ≤ y) {u : ℝ} (hu : 0 < u) :
    secWeight q t y u ≤ secWeight q t x u := by
  have hc : ConvexOn ℝ univ (fun z : ℝ => exp (-(z / (4 * u)))) := by
    refine ⟨convex_univ, ?_⟩
    intro z hz w hw a b ha hb hab
    have hp := convexOn_exp.2 (mem_univ (-(z / (4 * u)))) (mem_univ (-(w / (4 * u))))
      ha hb hab
    simp only [smul_eq_mul] at hp ⊢
    rwa [show -((a * z + b * w) / (4 * u)) =
      a * -(z / (4 * u)) + b * -(w / (4 * u)) by ring]
  have he := hc.secant_mono (mem_univ t) (mem_univ x) (mem_univ y) hx' hy' hxy
  unfold secWeight damp
  rw [sq_sqrt ht, sq_sqrt hx, sq_sqrt hy, mul_div_assoc, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (heat_pos hu).le
  rw [← neg_sub (exp (-(y / (4 * u)))), ← neg_sub (exp (-(x / (4 * u)))),
    neg_div, neg_div]
  exact neg_le_neg he

private theorem secWeight_integrable (hq : q ∈ Ioo (0:ℝ) 1) (t x : ℝ) :
    IntegrableOn (secWeight q t x) (Ioi 0) :=
  (L_diff_integrable hq (√t) (√x) 0).div_const _

private theorem slope_loss (hq : q ∈ Ioo (0:ℝ) 1) (t x : ℝ) :
    _root_.slope (fun z => L q (√z) 0) t x = pref q * ∫ u in Ioi 0, secWeight q t x u := by
  rw [slope_def_field, L_diff hq]
  unfold secWeight
  rw [integral_div, mul_div_assoc]

variable [IsProbabilityMeasure ν]

private theorem secWeight_form_integrable (hq : q ∈ Ioo (0:ℝ) 1) (hf : MemLp f 2 ν)
    (hη : η ∈ Icc (0:ℝ) 2) (t x : ℝ) :
    IntegrableOn (fun u => secWeight q t x u * gaussForm ν u η f) (Ioi 0) := by
  unfold secWeight
  simp_rw [div_mul_eq_mul_div]
  exact (form_step_integrable hq hf hη (√t) (√x)).div_const _

private theorem slope_form (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν)
    (hη : η ∈ Icc (0:ℝ) 2) (t x B : ℝ) :
    _root_.slope (fun z => form ν q (√z) B η f) t x =
      pref q * ∫ u in Ioi 0, secWeight q t x u * gaussForm ν u η f := by
  rw [slope_def_field, form_step_integral s p hf hη]
  unfold secWeight
  simp_rw [div_mul_eq_mul_div]
  rw [integral_div, mul_div_assoc]

private theorem slope_form_change (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν)
    (hη : η ∈ Icc (0:ℝ) 2) (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x ≠ t) (hy' : y ≠ t) (hxy : x ≤ y) (B : ℝ) :
    |_root_.slope (fun z => form ν q (√z) B η f) t x -
      _root_.slope (fun z => form ν q (√z) B η f) t y| ≤
    2 * |_root_.slope (fun z => L q (√z) 0) t x - _root_.slope (fun z => L q (√z) 0) t y| *
      mass ν f := by
  have hi := (secWeight_integrable s.exponent t x).sub' (secWeight_integrable s.exponent t y)
  have hj := (secWeight_form_integrable s.exponent hf hη t x).sub'
    (secWeight_form_integrable s.exponent hf hη t y)
  have hl (u : ℝ) (hu : 0 < u) := secWeight_anti q ht hx hy hx' hy' hxy hu
  have hn : 0 ≤ ∫ u in Ioi 0, secWeight q t x u * gaussForm ν u η f -
      secWeight q t y u * gaussForm ν u η f := by
    refine setIntegral_nonneg measurableSet_Ioi fun u hu => sub_nonneg.mpr ?_
    exact mul_le_mul_of_nonneg_right (hl u hu) (gaussForm_nonneg s p hf hu hη)
  have hn' : 0 ≤ ∫ u in Ioi 0, secWeight q t x u - secWeight q t y u :=
    setIntegral_nonneg measurableSet_Ioi fun u hu => sub_nonneg.mpr (hl u hu)
  have hu := setIntegral_mono_on hj (hi.mul_const (2 * mass ν f)) measurableSet_Ioi
    (fun u hu => by
      rw [← sub_mul]
      exact mul_le_mul_of_nonneg_left (gaussForm_le hf hu hη) (sub_nonneg.mpr (hl u hu)))
  rw [integral_mul_const] at hu
  rw [slope_form s p hf hη, slope_form s p hf hη, slope_loss s.exponent, slope_loss s.exponent,
    ← mul_sub, ← mul_sub (pref q) (∫ u in Ioi 0, secWeight q t x u),
    ← integral_sub (secWeight_form_integrable s.exponent hf hη t x)
      (secWeight_form_integrable s.exponent hf hη t y),
    ← integral_sub (secWeight_integrable s.exponent t x) (secWeight_integrable s.exponent t y),
    abs_of_nonneg (mul_nonneg (pref_pos s.exponent).le hn),
    abs_of_nonneg (mul_nonneg (pref_pos s.exponent).le hn')]
  linarith only [mul_le_mul_of_nonneg_left hu (pref_pos s.exponent).le]

theorem slope_formOp_change_ordered (s : Scales q R ε) (p : Profile ε ν)
    (hη : η ∈ Icc (0:ℝ) 2) (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x ≠ t) (hy' : y ≠ t) (hxy : x ≤ y) (B : ℝ) :
    ‖_root_.slope (fun z => formOp s p (√z) B η) t x -
      _root_.slope (fun z => formOp s p (√z) B η) t y‖ ≤
    2 * |_root_.slope (fun z => L q (√z) 0) t x -
      _root_.slope (fun z => L q (√z) 0) t y| := by
  let A z := formOp s p (√z) B η
  have he (z : ℝ) (v w : Space ν) :
      ⟪_root_.slope A t z v,w⟫_ℝ =
        (weak ν q (√z) B η v w - weak ν q (√t) B η v w) / (z-t) := by
    rw [slope_def_module]
    change ⟪(z-t)⁻¹ • (A z v - A t v),w⟫_ℝ = _
    unfold A
    rw [real_inner_smul_left, inner_sub_left, formOp_inner, formOp_inner]
    ring
  refine symmetric_diagonal_norm _ ?_ (by positivity) ?_
  · intro v w
    change ⟪_root_.slope A t x v - _root_.slope A t y v,w⟫_ℝ =
      ⟪_root_.slope A t x w - _root_.slope A t y w,v⟫_ℝ
    simp only [inner_sub_left, he, weak, Hilbert.polar_symm _ w v]
  · intro v
    have hd (z : ℝ) : ⟪_root_.slope A t z v,v⟫_ℝ =
        _root_.slope (fun r => form ν q (√r) B η v) t z := by
      rw [he,slope_def_field]
      unfold weak
      rw [(form_poly s p (√z) B η).polar_self, (form_poly s p (√t) B η).polar_self]
    change |⟪v,_root_.slope A t x v - _root_.slope A t y v⟫_ℝ| ≤ _
    rw [real_inner_comm, inner_sub_left, hd, hd, ← mass_space]
    exact slope_form_change s p (Lp.memLp v) hη ht hx hy hx' hy' hxy B

/-- Differentiability in the square of the horizontal frequency. -/
theorem formOp_sqrt_differentiableAt (s : Scales q R ε) (p : Profile ε ν)
    (hη : η ∈ Icc (0:ℝ) 2) (ht : 0 < t) (B : ℝ) :
    DifferentiableAt ℝ (fun z : ℝ => formOp s p (√z) B η) t := by
  let A (z : ℝ) := formOp s p (√z) B η
  let g (z : ℝ) := L q (√z) 0
  have hg : DifferentiableAt ℝ g t := by
    have he : g = (fun z : ℝ => (√z) ^ q * L q 1 0) :=
      funext fun z => L_at_zero s.exponent (sqrt_nonneg z)
    rw [he]
    have hd : DifferentiableAt ℝ (fun z : ℝ => √z) t :=
      differentiableAt_id.sqrt ht.ne'
    exact (hd.rpow_const (Or.inl (sqrt_pos_of_pos ht).ne')).mul_const _
  have hC : Cauchy (Filter.map (_root_.slope A t) (𝓝[≠] t)) := by
    refine Metric.cauchy_iff.mpr ⟨by infer_instance,fun δ hδ => ?_⟩
    obtain ⟨U,hU,hdiam⟩ := (Metric.cauchy_iff.mp hg.hasDerivAt.tendsto_slope.cauchy_map).2
      (δ/2) (half_pos hδ)
    have hV : {z : ℝ | 0 ≤ z ∧ z ≠ t ∧ _root_.slope g t z ∈ U} ∈ 𝓝[≠] t := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht), self_mem_nhdsWithin,
        mem_map.mp hU] with z hz hz' hz''
      exact ⟨(mem_Ioi.mp hz).le,hz',hz''⟩
    refine ⟨_, image_mem_map hV, ?_⟩
    rintro _ ⟨x,⟨hx,hx',hux⟩,rfl⟩ _ ⟨y,⟨hy,hy',huy⟩,rfl⟩
    have hd := hdiam _ hux _ huy
    rw [Real.dist_eq] at hd
    rw [dist_eq_norm]
    have hu : ‖_root_.slope A t x - _root_.slope A t y‖ ≤
        2 * |_root_.slope g t x - _root_.slope g t y| := by
      rcases le_total x y with hxy | hyx
      · exact slope_formOp_change_ordered s p hη ht.le hx hy hx' hy' hxy B
      · rw [norm_sub_rev, abs_sub_comm]
        exact slope_formOp_change_ordered s p hη ht.le hy hx hy' hx' hyx B
    exact hu.trans_lt (by linarith only [hd])
  obtain ⟨D,hD⟩ := cauchy_map_iff_exists_tendsto.mp hC
  exact (hasDerivAt_iff_tendsto_slope.mpr hD).differentiableAt

theorem formOp_differentiableAt (s : Scales q R ε) (p : Profile ε ν)
    (hη : η ∈ Icc (0:ℝ) 2) (hk : 0 < k) (B : ℝ) :
    DifferentiableAt ℝ (fun z : ℝ => formOp s p z B η) k := by
  have hd : DifferentiableAt ℝ (fun z : ℝ => z ^ 2) k := differentiableAt_id.pow 2
  refine ((formOp_sqrt_differentiableAt s p hη (sq_pos_of_pos hk) B).comp (f := fun z : ℝ => z ^ 2) k hd
    ).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hk] with z hz
  simp only [Function.comp_apply, sqrt_sq (mem_Ioi.mp hz).le]

theorem formOp_deriv_nonneg (s : Scales q R ε) (p : Profile ε ν) (hη : η ∈ Icc (0:ℝ) 2)
    (hk : 0 < k) (B : ℝ) (v : Space ν) :
    0 ≤ ⟪v,deriv (fun z => formOp s p z B η) k v⟫_ℝ := by
  have hd := (formOp_differentiableAt s p hη hk B).hasDerivAt.tendsto_slope.mono_left
    (nhdsGT_le_nhdsNE k)
  have hc : Continuous (fun T : Space ν →L[ℝ] Space ν => ⟪v,T v⟫_ℝ) :=
    continuous_const.inner (continuous_id.clm_apply continuous_const)
  refine ge_of_tendsto ((hc.tendsto _).comp hd) ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hkh := mem_Ioi.mp hh
  change 0 ≤ ⟪v,_root_.slope (fun z => formOp s p z B η) k h v⟫_ℝ
  rw [slope_def_module]
  change 0 ≤ ⟪v,(h-k)⁻¹ • (formOp s p h B η v - formOp s p k B η v)⟫_ℝ
  rw [real_inner_smul_right, inner_sub_right, formOp_self, formOp_self]
  exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hkh.le))
    (sub_nonneg.mpr (form_mono_frequency s p (Lp.memLp v) hη hk.le hkh.le B))

theorem formOp_deriv_bound (s : Scales q R ε) (p : Profile ε ν) (hη : η ∈ Icc (0:ℝ) 2)
    (hk : 0 < k) (B : ℝ) :
    ‖deriv (fun z => formOp s p z B η) k‖ ≤ 2 * L q 1 0 * k ^ (q - 1) := by
  have hd := (formOp_differentiableAt s p hη hk B).hasDerivAt.tendsto_slope.mono_left
    (nhdsGT_le_nhdsNE k)
  refine le_of_tendsto hd.norm ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hkh := mem_Ioi.mp hh
  have hδ := sub_pos.mpr hkh
  rw [slope_def_module, norm_smul, norm_of_nonneg (inv_nonneg.mpr hδ.le), inv_mul_le_iff₀ hδ]
  have hi := formOp_lip s p hη hk le_rfl hkh.le B B
  rw [abs_of_nonneg hδ.le, sub_self B, abs_zero, mul_zero, add_zero] at hi
  exact hi.trans_eq (mul_comm _ _)

theorem formOp_flux_deriv (s : Scales q R ε) (p : Profile ε ν) (hη : η ∈ Icc (0:ℝ) 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ k B : ℝ, 0 < k →
      DifferentiableAt ℝ (fun z => z • formOp s p z B η) k ∧
      ‖deriv (fun z => z • formOp s p z B η) k‖ ≤ C + 5 / 4 * |B| := by
  obtain ⟨C,hC,hf⟩ := formOp_flux_lip s p hη
  refine ⟨C,hC,fun k B hk => ?_⟩
  have hA : DifferentiableAt ℝ (fun z => z • formOp s p z B η) k :=
    differentiableAt_id.smul (formOp_differentiableAt s p hη hk B)
  refine ⟨hA,le_of_tendsto (hA.hasDerivAt.tendsto_slope.mono_left (nhdsGT_le_nhdsNE k)).norm ?_⟩
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hkh := mem_Ioi.mp hh
  have hδ := sub_pos.mpr hkh
  rw [slope_def_module, norm_smul, norm_of_nonneg (inv_nonneg.mpr hδ.le), inv_mul_le_iff₀ hδ]
  have hi := hf k h B hk.le (hk.trans hkh).le
  rw [abs_of_nonneg hδ.le] at hi
  exact hi.trans_eq (mul_comm _ _)

/-- The common derivative with respect to the exterior shear. -/
def shearOp (s : Scales q R ε) (p : Profile ε ν) : Space ν →L[ℝ] Space ν :=
  formOp s p 0 1 0 - formOp s p 0 0 0

theorem shearOp_self (s : Scales q R ε) (p : Profile ε ν) (v : Space ν) :
    ⟪v,shearOp s p v⟫_ℝ = Y ν v := by
  change ⟪v,formOp s p 0 1 0 v - formOp s p 0 0 0 v⟫_ℝ = _
  rw [inner_sub_right, formOp_self, formOp_self, form, form]
  ring

theorem shearOp_bounds (s : Scales q R ε) (p : Profile ε ν) :
    ‖shearOp s p‖ ≤ 5 / 4 ∧ ∀ v : Space ν, 3 / 4 * ‖v‖ ^ 2 ≤ ⟪v,shearOp s p v⟫_ℝ := by
  constructor
  · have h := formOp_change_bound s p (show (0:ℝ) ∈ Icc 0 2 by norm_num)
      (le_refl 0) (le_refl 0) 0 1
    simpa only [shearOp, sub_self, abs_zero, mul_zero, zero_add, sub_zero, abs_one,
      mul_one] using h
  · intro v
    rw [shearOp_self, ← mass_space]
    exact (Y_bounds s p (Lp.memLp v)).1

theorem formOp_shear (s : Scales q R ε) (p : Profile ε ν) (k B η : ℝ) :
    formOp s p k B η = formOp s p k 0 η + B • shearOp s p := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_right ℝ
  intro w
  change ⟪formOp s p k B η v,w⟫_ℝ =
    ⟪formOp s p k 0 η v + B • (formOp s p 0 1 0 v - formOp s p 0 0 0 v),w⟫_ℝ
  simp only [inner_add_left, real_inner_smul_left, inner_sub_left, formOp_inner]
  dsimp only [weak, Hilbert.polar, form]
  ring

theorem formOp_hasDerivAt_shear (s : Scales q R ε) (p : Profile ε ν) (k B η : ℝ) :
    HasDerivAt (fun b => formOp s p k b η) (shearOp s p) B := by
  have he : (fun b => formOp s p k b η) = (fun b => formOp s p k 0 η + b • shearOp s p) :=
    funext fun b => formOp_shear s p k b η
  rw [he]
  simpa only [one_smul] using
    (((hasDerivAt_id' B).smul_const (shearOp s p)).const_add (formOp s p k 0 η))

/-- For fixed squared frequency, the secant slopes on a real input
are antitone in the second squared frequency. -/
theorem form_sqrt_secant_anti (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν)
    (hη : η ∈ Icc (0:ℝ) 2) (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x ≠ t) (hy' : y ≠ t) (hxy : x ≤ y) (B : ℝ) :
    _root_.slope (fun z => form ν q (√z) B η f) t y ≤
      _root_.slope (fun z => form ν q (√z) B η f) t x := by
  rw [slope_form s p hf hη, slope_form s p hf hη]
  apply mul_le_mul_of_nonneg_left _ (pref_pos s.exponent).le
  refine setIntegral_mono_on (secWeight_form_integrable s.exponent hf hη t y)
    (secWeight_form_integrable s.exponent hf hη t x) measurableSet_Ioi fun u hu => ?_
  exact mul_le_mul_of_nonneg_right (secWeight_anti _ ht hx hy hx' hy' hxy hu)
    (gaussForm_nonneg s p hf hu hη)

end GsqgSingular.Band
