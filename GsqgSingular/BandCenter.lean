/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandShear
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-!
# Positive central shear

In the gap between the transitions one can differentiate the
zero-frequency kernel directly. This is a genuine derivative of the
integral profile U on the line, with the exponent-dependent prefactor.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology
namespace GsqgSingular.Band

variable {q R ε y z : ℝ} {ν : Measure ℝ}

def beta (ν : Measure ℝ) (q : ℝ) :=
  2 * q * d q * ∫ z, z ^ (-q-1) ∂ν

private def F (q y z : ℝ) := d q * ((z-y) ^ (-q) - (z+y) ^ (-q))
private def F' (q y z : ℝ) := q * d q * ((z-y) ^ (-q-1) + (z+y) ^ (-q-1))

private theorem F_diff (q : ℝ) (hy : y ∈ Ioo (-1/2:ℝ) (1/2)) (hz : 3/4 ≤ z) :
    HasDerivAt (fun u => F q u z) (F' q y z) y := by
  have hl : z-y ≠ 0 := ne_of_gt (by linarith [hy.2])
  have hr : z+y ≠ 0 := ne_of_gt (by linarith [hy.1])
  have h₁ := ((hasDerivAt_id' y).const_sub z).rpow_const (p := -q) (Or.inl hl)
  have h₂ := ((hasDerivAt_id' y).const_add z).rpow_const (p := -q) (Or.inl hr)
  unfold F F'
  convert ((h₁.sub h₂).const_mul (d q)) using 1
  ring

private theorem F'_bound (hq : q ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (-1/2:ℝ) (1/2))
    (hz : 3/4 ≤ z) :
    ‖F' q y z‖ ≤ 2 * q * d q * ((1:ℝ)/4) ^ (-q-1) := by
  have hl : (1:ℝ)/4 ≤ z-y := by linarith [hy.2]
  have hr : (1:ℝ)/4 ≤ z+y := by linarith [hy.1]
  have hh : -q-1 ≤ 0 := by linarith [hq.1]
  have hp : (0:ℝ) < 1/4 := by norm_num
  have h₁ := rpow_le_rpow_of_nonpos hp hl hh
  have h₂ := rpow_le_rpow_of_nonpos hp hr hh
  have h₃ := mul_pos hq.1 (d_pos hq)
  have hn := add_nonneg (rpow_nonneg (hp.le.trans hl) (-q-1)) (rpow_nonneg (hp.le.trans hr) (-q-1))
  rw [F',Real.norm_of_nonneg (mul_nonneg h₃.le hn)]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) h₃.le]

private theorem U_eq_F (s : Scales q R ε) (p : Profile ε ν) :
    U ν q =ᶠ[𝓝 0] fun y => ∫ z, F q y z ∂ν := by
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1:ℝ)/2 < 0)
    (by norm_num : (0:ℝ) < 1/2)] with y hy
  refine integral_congr_ae ?_
  filter_upwards [p.strip] with z hz
  have hz' := (s.point hz).1
  have hl : 0 < z-y := by linarith [hy.2]
  have hr : 0 < z+y := by linarith [hy.1]
  rw [abs_sub_comm,add_comm y z,abs_of_pos hl,abs_of_pos hr,base_eq hl,base_eq hr,F,
    rpow_neg hl.le,rpow_neg hr.le,mul_sub,div_eq_mul_inv,div_eq_mul_inv]

variable [IsProbabilityMeasure ν]

theorem beta_integral (s : Scales q R ε) (p : Profile ε ν) :
    Integrable (fun z : ℝ => z ^ (-q-1)) ν ∧ HasDerivAt (U ν q) (beta ν q) 0 := by
  have h₁ : ∀ᶠ y in 𝓝 (0:ℝ), AEStronglyMeasurable (F q y) ν := by
    refine Eventually.of_forall fun y => ?_
    exact (show Measurable (F q y) by unfold F; fun_prop).aestronglyMeasurable
  have h₂ : Integrable (F q 0) ν := by
    rw [show F q 0 = (0 : ℝ → ℝ) by funext z; simp [F]]
    exact integrable_zero ℝ ℝ ν
  have h₃ : AEStronglyMeasurable (F' q 0) ν :=
    (show Measurable (F' q 0) by unfold F'; fun_prop).aestronglyMeasurable
  obtain ⟨hi,hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by norm_num : (-1:ℝ)/2 < 0) (by norm_num : (0:ℝ) < 1/2))
    h₁ h₂ (F' := F' q) h₃
    (p.strip.mono fun _ hz y hy => F'_bound s.exponent hy (s.point hz).1)
    (integrable_const _) (p.strip.mono fun _ hz y hy => F_diff q hy (s.point hz).1)
  have he : F' q 0 = fun z : ℝ => 2 * q * d q * z ^ (-q-1) := by
    funext z
    rw [F',sub_zero,add_zero]
    ring
  rw [he] at hi hd
  rw [integral_const_mul] at hd
  have hp : 2 * q * d q ≠ 0 := (mul_pos (mul_pos (by norm_num) s.exponent.1) (d_pos s.exponent)).ne'
  refine ⟨?_, hd.congr_of_eventuallyEq (U_eq_F s p)⟩
  exact (hi.const_mul (2 * q * d q)⁻¹).congr
    (Eventually.of_forall fun z => inv_mul_cancel_left₀ hp _)

theorem beta_bounds (s : Scales q R ε) (p : Profile ε ν) :
    2 * q * d q * ((5:ℝ)/4) ^ (-q-1) ≤ beta ν q ∧
    beta ν q ≤ 2 * q * d q * ((3:ℝ)/4) ^ (-q-1) := by
  have hi := (beta_integral s p).1
  have hn : -q-1 ≤ 0 := by linarith [s.exponent.1]
  have hp : (0:ℝ) < 3/4 := by norm_num
  have h₁ := integral_mono_ae (integrable_const (((5:ℝ)/4) ^ (-q-1))) hi
    (p.strip.mono fun _ hz => rpow_le_rpow_of_nonpos (hp.trans_le (s.point hz).1) (s.point hz).2 hn)
  have h₂ := integral_mono_ae hi (integrable_const (((3:ℝ)/4) ^ (-q-1)))
    (p.strip.mono fun _ hz => rpow_le_rpow_of_nonpos hp (s.point hz).1 hn)
  simp only [integral_const,probReal_univ,one_smul] at h₁ h₂
  have hc := (mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) s.exponent.1) (d_pos s.exponent)).le
  exact ⟨mul_le_mul_of_nonneg_left h₁ hc,mul_le_mul_of_nonneg_left h₂ hc⟩

theorem beta_pos (s : Scales q R ε) (p : Profile ε ν) : 0 < beta ν q := by
  have := d_pos s.exponent
  have := s.exponent.1
  exact lt_of_lt_of_le (by positivity) (beta_bounds s p).1

end GsqgSingular.Band
