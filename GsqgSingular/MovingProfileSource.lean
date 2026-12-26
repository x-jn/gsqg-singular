/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.GraphKernelLinear
public import GsqgSingular.EarlyKernel

@[expose] public section

/-!
# The masked real part of the Fourier block

The horizontal tail estimate is uniform in the frequency and height.
We keep the signed profile in the input to use the actual normalization.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open EarlyKernel
open GraphKernel (source strip blockIntegral source_transform source_integrable greenConstant
  greenConstant_pos majorant majorant_nonneg majorant_le_tail tail_mass integral_tail)

variable {α d k y B : ℝ} {u : ℝ → ℂ}

def block (α d k y : ℝ) (u : ℝ → ℂ) :=
  ∫ z, outer d z * (source α k y u z).re ∂strip

def blockK (α : ℝ) :=
  2 * greenConstant α * (6 * (2 * (1 + 1 / (α-1)))) * (1/2:ℝ)^(1-α)

theorem blockK_pos (ha : 1 < α) (hu : α < 2) : 0 < blockK α := by
  have := greenConstant_pos ha hu
  have := sub_pos.mpr ha
  unfold blockK
  positivity

theorem outer_one (hd : 0 < d) {z : Point} (hz : PV.radius z ≤ d/2) :
    outer d z = 1 := by
  change PV.Convolution.square (dilate d z) = 1
  apply PV.Convolution.square_one
  rw [radius_dilate hd,inv_mul_le_iff₀ hd]
  linarith

theorem block_integrable (ha : 1 < α) (hu : α < 2) (hm : Measurable u)
    (hB : ∀ y, ‖u y‖ ≤ B) (d k y : ℝ) :
    Integrable (fun z => outer d z * (source α k y u z).re) strip := by
  have hi := (source_integrable ha hu k y hm hB).re
  exact hi.mono ((outer_smooth d).continuous.aestronglyMeasurable.mul hi.1)
    (Eventually.of_forall fun z => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (outer_le d z))

theorem block_error (ha : 1 < α) (hu : α < 2) (hd : 0 < d) (k : ℝ)
    (hm : Measurable u) (hB : ∀ y, ‖u y‖ ≤ B) (hs : ∀ t, u t ≠ 0 → |y-t| ≤ 3) :
    |block α d k y u - (blockIntegral α k y u).re| ≤ blockK α * B * d^(1-α) := by
  have hi := source_integrable ha hu k y hm hB
  have ht := block_integrable ha hu hm hB d k y
  have h₀ := (norm_nonneg _).trans (hB 0)
  have hG := greenConstant_pos ha hu
  have hd' := half_pos hd
  have he : Integrable (fun z : Point => GraphKernel.tail α (d/2) z.1) strip :=
    (tail_mass ha hd').1.comp_fst _
  have hR : (∫ z, (source α k y u z).re ∂strip) =
      (∫ z, source α k y u z ∂strip).re := integral_re hi
  have hi' : Integrable (fun z => (source α k y u z).re) strip := hi.re
  rw [block,← (source_transform ha hu k hm hB hs).2,← hR,
    ← integral_sub ht hi',← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (he.const_mul (2 * greenConstant α * B))
    (Eventually.of_forall fun z => ?_)).trans_eq ?_
  · change ‖outer d z * (source α k y u z).re - (source α k y u z).re‖ ≤ _
    rw [← sub_one_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    by_cases hz : PV.radius z ≤ d/2
    · rw [outer_one hd hz,sub_self,abs_zero,zero_mul,GraphKernel.tail]
      positivity
    have h₁ : |outer d z - 1| ≤ 2 := (abs_sub _ _).trans (by
      rw [abs_one]
      linarith [outer_le d z])
    have h₂ : ‖Riesz.G α z.1 z.2‖ ≤ greenConstant α * GraphKernel.tail α (d/2) z.1 := by
      have hr : Riesz.G α z.1 z.2 = greenConstant α * majorant α z := by
        simp [Riesz.G,GraphKernel.potential,GraphKernel.rpow_radius,majorant]
      rw [hr,Real.norm_of_nonneg (mul_nonneg hG.le (majorant_nonneg _ _))]
      exact mul_le_mul_of_nonneg_left (majorant_le_tail ha hd' (le_of_not_ge hz)) hG.le
    refine (mul_le_mul h₁ (Complex.abs_re_le_norm _) (abs_nonneg _) zero_le_two).trans ?_
    rw [source,norm_mul,norm_mul,Riesz.wave_norm,one_mul,Complex.norm_real]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul h₂ (hB _) (norm_nonneg _)
      ((norm_nonneg _).trans h₂)) zero_le_two).trans_eq ?_
    ring
  · rw [integral_const_mul,integral_tail ha hd',GraphKernel.tailMass,blockK,
      show d/2 = (1/2:ℝ)*d by ring,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) hd.le]
    ring

theorem block_limit (ha : 1 < α) (hu : α < 2) (k : ℝ)
    (hm : Measurable u) (hB : ∀ y, ‖u y‖ ≤ B) (hs : ∀ t, u t ≠ 0 → |y-t| ≤ 3) :
    Tendsto (fun d => block α d k y u) atTop (𝓝 (blockIntegral α k y u).re) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h : Tendsto (fun d : ℝ => blockK α * B * d^(1-α)) atTop (𝓝 0) := by
    simpa only [neg_sub,mul_zero] using
      (tendsto_rpow_neg_atTop (sub_pos.mpr ha)).const_mul (blockK α * B)
  refine squeeze_zero' (Eventually.of_forall fun d => norm_nonneg _) ?_ h
  filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
  rw [Real.norm_eq_abs]
  exact block_error ha hu hd k hm hB hs

end GsqgSingular.MovingProfile
end
