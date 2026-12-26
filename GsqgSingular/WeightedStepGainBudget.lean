/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepAffine
public import GsqgSingular.HyperplaneWaveScale
public import GsqgSingular.HyperplaneSpectrum

@[expose] public section

/-!
# The shear perturbation on the whole affine interval

With the linear prefactor in the group bound, the smallness test
requires only a fixed power of L against the remaining factor Q.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set MeasureTheory Filter Hyperplane
open Band (Scales Profile)

set_option maxHeartbeats 700000

variable {C κ Q a q R ε f r : ℝ}

def affineError (κ Q a : ℝ) := (5/4 * κ) * (Q^(-3:ℝ) * (1-a))

theorem affineError_nonneg (hκ : 0 ≤ κ) (hQ : 0 < Q) (ha : a ≤ 0) :
    0 ≤ affineError κ Q a := by
  have hs : 0 ≤ 1-a := sub_nonneg.mpr (ha.trans zero_le_one)
  unfold affineError
  positivity

theorem gain_budget (hC : 0 ≤ C) (hκ : 0 ≤ κ) :
    ∀ᶠ L : ℝ in atTop, ∀ {a : ℝ}, a ≤ 0 → 1-a ≤ L^43 →
      2*C*(1-a) * affineError κ (scaleQ L) a * (-a) ≤ (scaleQ L^2)⁻¹ / 2 := by
  filter_upwards [power_vs_scale (4*C*(5/4*κ)) 129 zero_lt_one,
    eventually_gt_atTop (0:ℝ)] with L h hL
  rw [Real.rpow_one] at h
  intro a ha ht
  let Q := scaleQ L
  have hQ : 0 < Q := scaleQ_pos L
  have hs : 0 ≤ 1-a := sub_nonneg.mpr (ha.trans zero_le_one)
  have hb : -a ≤ L^43 := by linarith only [ht]
  have hr : affineError κ Q a ≤ (5/4*κ) * ((Q^3)⁻¹ * L^43) := by
    rw [affineError,Real.rpow_neg hQ.le,Real.rpow_ofNat]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by positivity))
      (by positivity)
  have hk : 2*C*(1-a) ≤ 2*C*L^43 := mul_le_mul_of_nonneg_left ht (by positivity)
  calc
    _ ≤ 2*C*L^43 * ((5/4*κ) * ((Q^3)⁻¹ * L^43)) * L^43 :=
      mul_le_mul (mul_le_mul hk hr (affineError_nonneg hκ hQ ha) (by positivity))
        hb (neg_nonneg.mpr ha) (by positivity)
    _ = (4*C*(5/4*κ) * L^129) / (2*Q^3) := by field_simp; ring
    _ ≤ Q / (2*Q^3) := div_le_div_of_nonneg_right h (by positivity)
    _ = (Q^2)⁻¹ / 2 := by field_simp

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem affine_difference (σ : Scales q R ε) (p : Profile ε ν)
    (hQ : 0 < Q) (hr : r ∈ Icc a 0) (hf : 0 < f) (hf' : f ≤ κ) :
    ‖atFrequency σ p f 0 - atFrequency σ p f (affineShear Q r)‖ ≤ affineError κ Q a := by
  obtain ⟨_,_,hh⟩ := harmonic_bound σ p
  have hs : 0 < 1-r := sub_pos.mpr (hr.2.trans_lt zero_lt_one)
  have hB : 0 < affineShear Q r := by unfold affineShear; positivity
  have h₀ := hh 1 f f (affineShear Q r) zero_le_one hf.le hf.le
  rw [mul_one,sub_self,abs_zero,mul_zero,zero_add,one_mul,abs_of_pos hB] at h₀
  rw [norm_sub_rev]
  refine h₀.trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left hf' (by norm_num))
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hr.1 _) (by positivity)) hB.le
    (mul_nonneg (by norm_num) (hf.le.trans hf'))

end GsqgSingular.WeightedStep
