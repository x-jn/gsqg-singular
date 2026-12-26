/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.MonotoneBandDeriv
public import GsqgSingular.MonotoneBandStrict

@[expose] public section

/-!
# Strict positivity of the operator derivative

Concavity in the squared frequency bounds the derivative on a test
vector below by a forward secant. Its numerator is strictly positive
for each nonzero vector.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace Topology
namespace GsqgSingular.Band

variable {q R ε k h η : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem formOp_deriv_lower (s : Scales q R ε) (p : Profile ε ν) (hη : η ∈ Icc (0:ℝ) 2)
    (hk : 0 < k) (hkh : k < h) (B : ℝ) (v : Space ν) :
    2*k * ((form ν q h B η v - form ν q k B η v) / (h^2 - k^2)) ≤
      ⟪v,deriv (fun z => formOp s p z B η) k v⟫_ℝ := by
  let F (z : ℝ) := form ν q z B η v
  let c := (F h - F k) / (h^2 - k^2)
  have hh := hk.trans hkh
  have hh' := pow_lt_pow_left₀ hkh hk.le (by decide : 2 ≠ 0)
  have hc : 0 ≤ c :=
    div_nonneg (sub_nonneg.mpr (form_mono_frequency s p (Lp.memLp v) hη hk.le hkh.le B))
      (sub_nonneg.mpr hh'.le)
  have hd := (formOp_differentiableAt s p hη hk B).hasDerivAt.tendsto_slope.mono_left
    (nhdsGT_le_nhdsNE k)
  have hcont : Continuous (fun T : Space ν →L[ℝ] Space ν => ⟪v,T v⟫_ℝ) :=
    continuous_const.inner (continuous_id.clm_apply continuous_const)
  refine ge_of_tendsto ((hcont.tendsto _).comp hd) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hkh)]
    with x hx hx'
  have hkx := mem_Ioi.mp hx
  have hx₀ := hk.trans hkx
  have hxx := pow_lt_pow_left₀ hkx hk.le (by decide : 2 ≠ 0)
  have hy := form_sqrt_secant_anti s p (Lp.memLp v) hη (sq_nonneg k) (sq_nonneg x)
    (sq_nonneg h) hxx.ne' hh'.ne'
    (pow_le_pow_left₀ hx₀.le (mem_Iio.mp hx').le _) B
  rw [slope_def_field, slope_def_field, sqrt_sq hh.le, sqrt_sq hk.le, sqrt_sq hx₀.le] at hy
  change c ≤ (F x - F k) / (x^2 - k^2) at hy
  have hi := (le_div_iff₀ (sub_pos.mpr hxx)).mp hy
  change 2*k * c ≤ ⟪v,_root_.slope (fun z => formOp s p z B η) k x v⟫_ℝ
  rw [slope_def_module]
  change 2*k * c ≤ ⟪v,(x-k)⁻¹ • (formOp s p x B η v - formOp s p k B η v)⟫_ℝ
  rw [real_inner_smul_right, inner_sub_right, formOp_self, formOp_self,
    le_inv_mul_iff₀ (sub_pos.mpr hkx)]
  change (x-k) * (2*k*c) ≤ F x - F k
  linarith only [hi, mul_nonneg hc (sq_nonneg (x-k))]

theorem formOp_deriv_pos (s : Scales q R ε) (p : Profile ε ν) (hη : η ∈ Icc (0:ℝ) 2)
    (hk : 0 < k) (B : ℝ) {v : Space ν} (hv : v ≠ 0) :
    0 < ⟪v,deriv (fun z => formOp s p z B η) k v⟫_ℝ := by
  have hm : 0 < mass ν v := by
    rw [mass_space]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv)
  have hh : k < k + 1 := by linarith
  exact lt_of_lt_of_le (mul_pos (by positivity : 0 < 2 * k) (div_pos
    (sub_pos.mpr (form_strict_frequency s p (Lp.memLp v) hη hk.le hh B hm))
    (sub_pos.mpr (pow_lt_pow_left₀ hh hk.le (by decide : 2 ≠ 0)))))
    (formOp_deriv_lower s p hη hk hh B v)

end GsqgSingular.Band
