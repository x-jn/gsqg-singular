/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.MonotoneBandKernel
public import GsqgSingular.BandAction

@[expose] public section

/-!
# Integral representation of the operator derivatives

Test the frequency derivative against another vector and differentiate
the original weak action. The resulting kernel is bounded uniformly on
the whole strip at fixed positive frequency. It also represents the
derivative as an equality of functions almost everywhere.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace Topology
namespace GsqgSingular.Band

variable {q R ε k h η : ℝ} {ν : Measure ℝ} {f g : ℝ → ℝ}

private theorem powerPair_hasDerivAt (s : Scales q R ε) (hk : 0 < k) (B η : ℝ)
    (f g : ℝ → ℝ) {w : ℝ × ℝ} (hw : w.1 ∈ I ε ∧ w.2 ∈ I ε) (hne : w.1 ≠ w.2) :
    HasDerivAt (fun x => powerPair q x B η f g w)
      (gainRate q k η w * (g w.1 * f w.2)) k := by
  let c := (weight q B w * f w.1 - (base q (a w) - base q (r w)) * f w.2) * g w.1
  refine (((gain_hasDerivAt s.exponent hk η w).mul_const (g w.1 * f w.2)).const_add c
    ).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  have ha : a w ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hne)
  have hr : r w ≠ 0 := (zero_lt_one.trans_le (s.geom hw).2.2.1).ne'
  simp only [powerPair,row,kernel,gain,c,G,ite_eq_right ha,ite_eq_right hr]
  ring

private theorem gainRate_local (s : Scales q R ε) (hk : 0 < k) (hη : η ∈ Icc (0:ℝ) 2)
    (hh : k/2 < h) {w : ℝ × ℝ} (hw : w.1 ∈ I ε ∧ w.2 ∈ I ε) :
    ‖gainRate q h η w‖ ≤ 2 * L q 1 0 * (q * (k/2) ^ (q-1)) := by
  have hp := half_pos hk
  obtain ⟨hn,hu⟩ := gainRate_bounds s (hp.trans hh) hη hw
  rw [norm_of_nonneg hn]
  exact hu.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_nonpos hp hh.le (sub_nonpos.mpr s.exponent.2.le)) s.exponent.1.le)
    (mul_nonneg (by norm_num) (L_nonneg s.exponent 1 0)))

variable [IsProbabilityMeasure ν]

theorem powerPair_integral_deriv (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hη : η ∈ Icc (0:ℝ) 2) (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) (B : ℝ) :
    Integrable (fun w => gainRate q k η w * (g w.1 * f w.2)) (ν.prod ν) ∧
    HasDerivAt (fun x => ∫ w, powerPair q x B η f g w ∂ν.prod ν)
      (∫ w, gainRate q k η w * (g w.1 * f w.2) ∂ν.prod ν) k := by
  have hi := (hg.integrable (by norm_num)).mul_prod (hf.integrable (by norm_num))
  let C := 2 * L q 1 0 * (q * (k/2) ^ (q-1))
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x => powerPair q x B η f g)
    (F' := fun x w => gainRate q x η w * (g w.1 * f w.2))
    (bound := fun w => C * ‖g w.1 * f w.2‖)
    (Ioi_mem_nhds (half_lt_self hk))
    (Eventually.of_forall fun x => (power_integrable s p hf hg x B η).1)
    (power_integrable s p hf hg k B η)
    ((gainRate_measurable s.exponent hk η).aestronglyMeasurable.mul hi.1) ?_
    (hi.norm.const_mul C) ?_
  · filter_upwards [p.pairs] with w hw
    intro x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (gainRate_local s hk hη hx hw) (norm_nonneg _)
  · filter_upwards [p.pairs,p.separated] with w hw hne
    intro x hx
    exact powerPair_hasDerivAt s ((half_pos hk).trans hx) B η f g hw hne

theorem formOp_deriv_kernel (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hη : η ∈ Icc (0:ℝ) 2) (B : ℝ) (f g : Space ν) :
    ⟪deriv (fun x => formOp s p x B η) k f,g⟫_ℝ =
      ∫ w, gainRate q k η w * (g w.1 * f w.2) ∂ν.prod ν := by
  let φ : (Space ν →L[ℝ] Space ν) →L[ℝ] ℝ :=
    (innerSL ℝ g).comp (ContinuousLinearMap.apply ℝ (Space ν) f)
  have he (T : Space ν →L[ℝ] Space ν) : φ T = ⟪T f,g⟫_ℝ := by
    change ⟪g,T f⟫_ℝ = ⟪T f,g⟫_ℝ
    exact real_inner_comm (T f) g
  have hd := φ.hasFDerivAt.comp_hasDerivAt k
    (formOp_differentiableAt s p hη hk B).hasDerivAt
  rw [← he]
  refine hd.unique ?_
  refine (powerPair_integral_deriv s p hk hη (Lp.memLp f) (Lp.memLp g) B).2
    |>.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  dsimp only [Function.comp_apply]
  rw [he,formOp_inner,weak_action s p,
    integral_prod _ (power_integrable s p (Lp.memLp f) (Lp.memLp g) x B η)]
  simp only [powerPair,action,integral_mul_const]

theorem formOp_deriv_ae (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hη : η ∈ Icc (0:ℝ) 2) (B : ℝ) (f : Space ν) :
    (fun y => ∫ z, gainRate q k η (y,z) * f z ∂ν) =ᵐ[ν]
      deriv (fun x => formOp s p x B η) k f := by
  let v := deriv (fun x => formOp s p x B η) k f
  have hi : Integrable (fun w => gainRate q k η w * f w.2) (ν.prod ν) := by
    simpa only [one_mul] using
      (powerPair_integral_deriv s p hk hη (Lp.memLp f) (memLp_const (1:ℝ)) B).1
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hi.integral_prod_left
    ((Lp.memLp v).integrable (by norm_num)) ?_
  intro U hU hfin
  let g := indicatorConstLp 2 hU hfin.ne (1:ℝ)
  have he := formOp_deriv_kernel s p hk hη B f g
  rw [real_inner_comm, L2.inner_indicatorConstLp_one hU hfin.ne, integral_prod _
    (powerPair_integral_deriv s p hk hη (Lp.memLp f) (Lp.memLp g) B).1] at he
  rw [he,← integral_indicator hU]
  refine integral_congr_ae ?_
  have hg : ⇑g =ᵐ[ν] U.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  filter_upwards [hg] with y hy
  by_cases hu : y ∈ U <;> simp [hy,hu]

end GsqgSingular.Band
