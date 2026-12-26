/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothMoment
public import GsqgSingular.BandSmoothZero
public import GsqgSingular.BandSmoothMultiplier

@[expose] public section

/-! # One exact gain in the Fourier moment norm -/

noncomputable section
open Set MeasureTheory Filter Real
open scoped FourierTransform ContDiff
namespace GsqgSingular.Band.Smooth

variable {q r C M k : ℝ} {f m : ℝ → ℂ}

theorem Moment.product_bound (h : Moment f r C) (hq : q ∈ Ioo (0:ℝ) 1) (hk : 0 < k)
    (hm : Decays m (|r+(1-q)|+2) M) {ξ u : ℝ} (hu : u ≠ ξ) :
    W (r+(1-q)) ξ * ‖𝓕 m u * 𝓕 (potential q k f) (ξ-u)‖ ≤
      M * tail u * spectralBound q r C f (ξ-u) := by
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_right (W_split_signed _ ξ u) (by positivity)).trans ?_
  rw [mul_mul_mul_comm]
  have := W_pos (r+(1-q)) (ξ-u)
  have := tail_pos u
  have := hm.nonneg
  exact mul_le_mul (hm.tail _) (h.spectral hq hk (sub_ne_zero.mpr hu.symm))
    (by positivity) (by positivity)

theorem Moment.product_integral (h : Moment f r C) (hq : q ∈ Ioo (0:ℝ) 1) (hk : 0 ≤ k)
    (hs : ContDiff ℝ ∞ m) (hc : HasCompactSupport m) (hm : Decays m (|r+(1-q)|+2) M)
    (hi : ∀ k > 0, Integrable (fun z => m z * potential q k f z)) :
    Integrable (fun z => W (r+(1-q)) z * ‖𝓕 (fun v => m v * potential q k f v) z‖) ∧
      (∫ z, W (r+(1-q)) z * ‖𝓕 (fun v => m v * potential q k f v) z‖) ≤
        (M * tailMass * symbolCost q r)*C := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  let H := fun u => M * tail u
  let K := spectralBound q r C f
  let J := convolution H K L volume
  have hh : Integrable H := tail_integrable.const_mul M
  have hh' := hm.nonneg
  have ht := tailMass_nonneg
  have hK : Integrable K := h.spectralBound_integrable hq
  have hJ : Integrable J := hh.integrable_convolution L hK
  let F := fun z => m z * potential q k f z
  let j := fun z => W (r+(1-q)) z * ‖𝓕 F z‖
  have him : Integrable m := hs.continuous.integrable_of_hasCompactSupport hc
  have hj : ∀ᵐ ξ ∂volume, j ξ ≤ J ξ := by
    filter_upwards [hh.ae_convolution_exists L hK] with ξ hξ
    dsimp only [j,F]
    refine localized_transfer hq h.integrable him hi _ _ ?_ hk
    intro k hk
    rw [fourier_product him
      hs.continuous (smooth_transform_integrable hs hc)
      (potential_integrable hq hk h.integrable).1]
    rw [← Real.norm_of_nonneg (W_pos (r+(1-q)) ξ).le,← norm_smul,← integral_smul]
    refine norm_integral_le_of_norm_le hξ ?_
    filter_upwards [volume.ae_ne ξ] with u hu
    rw [norm_smul,Real.norm_of_nonneg (W_pos _ _).le]
    exact h.product_bound hq hk hm hu
  have hF : Continuous (𝓕 F) := continuous_fourier_of_integrable
    (localized_integrable hq h.integrable him hi hk)
  have hj' : Integrable j := by
    refine hJ.mono' ((W_continuous _).mul hF.norm).aestronglyMeasurable (hj.mono fun z hz => ?_)
    dsimp only [j]
    rw [Real.norm_of_nonneg (mul_nonneg (W_pos _ _).le (norm_nonneg _))]
    exact hz
  refine ⟨hj',(integral_mono_ae hj' hJ hj).trans ?_⟩
  unfold J
  rw [integral_convolution L hh hK]
  change (∫ u, M * tail u) * (∫ z, spectralBound q r C f z) ≤ _
  rw [integral_const_mul,← show tailMass = ∫ u, tail u from rfl,
    mul_assoc (M * tailMass)]
  exact mul_le_mul_of_nonneg_left (h.spectralBound_mass hq) (by positivity)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {K : Set P} {a : P → ℝ → ℂ}

theorem Family.moment_gain (ha : Family K a) (hc : IsCompact K)
    (hq : q ∈ Ioo (0:ℝ) 1) (r : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ p ∈ K, ∀ k ≥ 0, ∀ (f : ℝ → ℂ) (C : ℝ), Moment f r C →
      Moment (fun z => a p z * potential q k f z) (r+(1-q)) (A*C) := by
  obtain ⟨M,hM,hm⟩ := ha.decays hc (|r+(1-q)|+2)
  obtain ⟨D,hD,hd⟩ := ha.potential_gain hc hq (le_rfl : (0:ℝ) ≤ 0)
  refine ⟨max D (M * tailMass * symbolCost q r),hD.trans (le_max_left _ _),?_⟩
  intro p hp k hk f C h
  have hi (k : ℝ) (hk : 0 < k) := (hd p hp k hk _ _ h.integrable h.zero).1
  have him : Integrable (a p) := (ha.slice p).continuous.integrable_of_hasCompactSupport (ha.compact hp)
  obtain ⟨hf,hb⟩ := h.product_integral hq hk (ha.slice p) (ha.compact hp) (hm p hp) hi
  refine ⟨localized_integrable hq h.integrable him hi hk,
    ⟨mul_nonneg (hD.trans (le_max_left _ _)) h.nonneg,?_⟩,hf,
    hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h.nonneg)⟩
  intro ξ
  refine localized_transfer hq h.integrable him hi _ ξ ?_ hk
  intro k hk
  have hs := (hd p hp k hk _ _ h.integrable h.zero).2
  exact (hs.weaken (by linarith [hq.2])
    (mul_le_mul_of_nonneg_right (le_max_left _ _) h.nonneg)).bound ξ

end GsqgSingular.Band.Smooth
