/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothWeight

@[expose] public section

/-!
# Uniform gain at every positive horizontal frequency

The multiplier loses uniform boundedness at the origin as k tends to
zero. The only price for this is the mass of |ξ|^(q-1) on [-1,1].
No positive lower frequency cutoff enters the estimates.
-/

noncomputable section
open Set MeasureTheory Filter Real
open scoped FourierTransform ContDiff
namespace GsqgSingular.Band.Smooth

variable {q k r M C : ℝ} {m f : ℝ → ℂ}

def low (q : ℝ) : ℝ → ℝ :=
  (Icc (-1:ℝ) 1).indicator fun z => |z| ^ (-(1-q))

def loss (q : ℝ) : ℝ := (2 : ℝ) ^ (1-q) * (tailMass + ∫ z, low q z)

theorem low_nonneg (q z : ℝ) : 0 ≤ low q z :=
  indicator_nonneg (fun x _ => rpow_nonneg (abs_nonneg x) _) _

theorem low_integrable (hq : q ∈ Ioo (0:ℝ) 1) : Integrable (low q) := by
  have hi : LocallyIntegrable (fun z : ℝ => |z| ^ (-(1-q))) := by
    refine locallyIntegrable_of_norm_le_rpow (α := 1-q) (C := 1) (by simp)
      (by simpa using hq.1) ?_
      ((show Measurable (fun z : ℝ => |z| ^ (-(1-q))) by fun_prop).aestronglyMeasurable)
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_of_nonneg (rpow_nonneg (abs_nonneg _) _),Real.norm_eq_abs,one_mul]
  exact (hi.integrableOn_isCompact isCompact_Icc).integrable_indicator measurableSet_Icc

theorem loss_nonneg (q : ℝ) : 0 ≤ loss q :=
  mul_nonneg (by positivity) (add_nonneg tailMass_nonneg (integral_nonneg (low_nonneg q)))

theorem symbol_bound (hq : q ∈ Ioo (0:ℝ) 1) (hk : 0 < k) {z : ℝ} (hz : z ≠ 0) :
    W (1-q) z * ‖(Riesz.multiplier q k (2*π*z) : ℂ)‖ ≤
      2 ^ (1-q) * (1 + low q z) := by
  have hs := sub_pos.mpr hq.2
  have h := abs_pos.mpr hz
  have h₂ : |z|^2 ≤ k^2 + (2*π*z)^2 := by
    rw [sq_abs,mul_pow]
    have he : 1 ≤ (2*π)^2 := one_le_pow₀ (by linarith [two_le_pi])
    linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg z),sq_nonneg k]
  have hm : ‖(Riesz.multiplier q k (2*π*z) : ℂ)‖ ≤ |z|^(-(1-q)) := by
    rw [Riesz.multiplier,ite_eq_right (fun h => hk.ne' h.1),Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have ht := rpow_le_rpow_of_nonpos (sq_pos_of_pos h) h₂
      (show -((1-q)/2) ≤ 0 by linarith)
    rwa [← rpow_two |z|,← rpow_mul h.le,show 2 * (-((1-q)/2)) = -(1-q) by ring] at ht
  refine (mul_le_mul_of_nonneg_left hm (W_pos _ _).le).trans ?_
  rcases le_total |z| 1 with h₀ | h₀
  · rw [low,indicator_of_mem (abs_le.mp h₀)]
    exact mul_le_mul (rpow_le_rpow (by positivity) (by linarith) hs.le)
      (le_add_of_nonneg_left zero_le_one) (by positivity) (by positivity)
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_right (low_nonneg q z)))
  calc
    _ ≤ (2 * |z|) ^ (1-q) * |z|^(-(1-q)) :=
      mul_le_mul_of_nonneg_right (rpow_le_rpow (by positivity) (by linarith) hs.le) (by positivity)
    _ = _ := by
      rw [mul_rpow (by positivity) h.le,mul_assoc,← rpow_add h,add_neg_cancel,rpow_zero,mul_one]

private theorem product_bound (hq : q ∈ Ioo (0:ℝ) 1) (hk : 0 < k) (hr : 0 ≤ r)
    (hf : Integrable f) (hd : Decays f r C) (hm : Decays m (r + (1-q) + 2) M)
    {ξ u : ℝ} (h : u ≠ ξ) :
    W (r+(1-q)) ξ * ‖𝓕 m u * 𝓕 (potential q k f) (ξ-u)‖ ≤
      M * C * 2 ^ (1-q) * (tail u + low q (ξ-u)) := by
  have hs := sub_pos.mpr hq.2
  have hu := sub_ne_zero.mpr h.symm
  have hn := low_nonneg q (ξ-u)
  have hM := hm.nonneg
  have hC := hd.nonneg
  rw [fourier_potential hq hk hf,norm_mul,norm_mul]
  refine (mul_le_mul_of_nonneg_right (W_split (add_nonneg hr hs.le) ξ u) (by positivity)).trans ?_
  rw [W_add r (1-q) (ξ-u)]
  calc
    _ = (W (r+(1-q)) u * ‖𝓕 m u‖) * (W r (ξ-u) * ‖𝓕 f (ξ-u)‖) *
        (W (1-q) (ξ-u) * ‖(Riesz.multiplier q k (2*π*(ξ-u)) : ℂ)‖) := by ring
    _ ≤ (M * tail u) * C * (2 ^ (1-q) * (1 + low q (ξ-u))) := by
      have hp := tail_pos u
      have h₁ := W_pos r (ξ-u)
      have h₂ := W_pos (1-q) (ξ-u)
      exact mul_le_mul (mul_le_mul (hm.tail _) (hd.bound _) (by positivity) (by positivity))
        (symbol_bound hq hk hu) (by positivity) (by positivity)
    _ = M * C * 2 ^ (1-q) * (tail u + tail u * low q (ξ-u)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_of_le_one_left hn (tail_le_one _))) (by positivity)

theorem gain (hq : q ∈ Ioo (0:ℝ) 1) (hk : 0 < k) (hr : 0 ≤ r)
    (hf : Integrable f) (hd : Decays f r C)
    (hs : ContDiff ℝ ∞ m) (hc : HasCompactSupport m) (hm : Decays m (r+(1-q)+2) M) :
    Decays (fun z => m z * potential q k f z) (r+(1-q)) (M * C * loss q) := by
  have hM := hm.nonneg
  have hC := hd.nonneg
  refine ⟨mul_nonneg (mul_nonneg hM hC) (loss_nonneg q),fun ξ => ?_⟩
  have hi := low_integrable hq
  have hp := hi.comp_sub_left ξ
  have h := (tail_integrable.add hp).const_mul (M*C*2^(1-q))
  rw [fourier_product (hs.continuous.integrable_of_hasCompactSupport hc)
    hs.continuous (smooth_transform_integrable hs hc) (potential_integrable hq hk hf).1]
  rw [← Real.norm_of_nonneg (W_pos (r+(1-q)) ξ).le,← norm_smul,← integral_smul]
  refine le_trans (norm_integral_le_of_norm_le h ?_) ?_
  · filter_upwards [volume.ae_ne ξ] with u hu
    rw [norm_smul,Real.norm_of_nonneg (W_pos _ _).le]
    exact product_bound hq hk hr hf hd hm hu
  simp only [Pi.add_apply,integral_const_mul,integral_add tail_integrable hp,
    integral_sub_left_eq_self,loss,tailMass,mul_assoc]
  exact le_rfl

end GsqgSingular.Band.Smooth
