module

public import GsqgSingular.HyperplaneWave

@[expose] public section

/-!
# Principal-wave error scales

The polynomial price of freezing is absorbed by a sixth of a power of Q.
The transport price from the earlier interval is absorbed by the full
exponential separation between the two junctions.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open Set Filter
open FirstScale (growth duration)

variable {c C D : ℝ}

theorem power_vs_scale (M : ℝ) (n : ℕ) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, M * L ^ n ≤ scaleQ L ^ c := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop M,
    Real.tendsto_log_atTop.eventually_ge_atTop (((n+1:ℕ):ℝ) / c)] with L hL hM h
  have hl := zero_lt_one.trans_le hL
  refine (mul_le_mul_of_nonneg_right hM (pow_nonneg hl.le n)).trans ?_
  rw [← pow_succ', ← Real.log_le_log_iff (pow_pos hl _) (Real.rpow_pos_of_pos (scaleQ_pos L) _),
    Real.log_pow, Real.log_rpow (scaleQ_pos L),scaleQ,Real.log_exp,sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀' hc).mp h) (Real.log_nonneg hL)

theorem scale_vs_exp (M : ℝ) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, scaleQ L ^ M ≤ Real.exp (c * L) := by
  have h := ((isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1)).const_mul_left M).def hc
  filter_upwards [eventually_gt_atTop (0:ℝ),h] with L hL h
  rw [show (2:ℝ) = ↑(2:ℕ) by norm_num,Real.rpow_natCast,Real.rpow_one,
    Real.norm_of_nonneg hL.le] at h
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos (scaleQ_pos L) _) (Real.exp_pos _),
    Real.log_rpow (scaleQ_pos L),scaleQ,Real.log_exp,Real.log_exp]
  exact (Real.le_norm_self _).trans h

theorem wave_defect (hC : 0 < C) (hD : 0 < D) :
    ∀ᶠ L : ℝ in atTop, ∀ k, 2 * (C * cost L (scaleMu L) k) * (D * (Real.sqrt (scaleQ L))⁻¹)
      ≤ scaleQ L ^ (-(1/3):ℝ) / 2 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    power_vs_scale (4*C*D) 82 (by norm_num : (0:ℝ) < 1/6)] with L hL h
  intro k
  have hq := scaleQ_pos L
  have hs := (mul_le_mul_of_nonneg_left (cost_scale hL k)
    (by positivity : 0 ≤ 4*C*D)).trans h
  have he : scaleQ L ^ (-(1/3):ℝ) * Real.sqrt (scaleQ L) = scaleQ L ^ (1/6:ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hq]
    norm_num
  rw [← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (Real.sqrt_pos.mpr hq),div_mul_eq_mul_div,he]
  linarith only [hs]

theorem wave_tail (n : ℕ) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ {l r₀ : ℝ}, 0 < l → 0 < r₀ →
      let S := duration c l L
      let ρ := radius (l * scaleMu L) r₀
      ∀ r, -S ≤ r → 2 * scaleQ L ^ n * ρ (-2*S) ≤ scaleQ L ^ (-(1/3):ℝ) / 2 * ρ r := by
  filter_upwards [eventually_gt_atTop (0:ℝ),scaleQ_tendsto.eventually_ge_atTop 4,
    scale_vs_exp ((n:ℝ)+4/3) hc] with L hL hQ h
  intro l r₀ hl hr₀ S ρ r hr
  have hq := scaleQ_pos L
  have hh : 0 < l * scaleMu L := by unfold scaleMu; positivity
  have h₁ : 4 * scaleQ L ^ n ≤ scaleQ L ^ (-(1/3):ℝ) * Real.exp (c * L) := by
    refine (mul_le_mul_of_nonneg_right hQ (pow_nonneg hq.le n)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hq.le _))
    rw [← pow_succ',← Real.rpow_natCast,← Real.rpow_add hq,Nat.cast_succ]
    exact le_of_eq (congrArg (fun z : ℝ => scaleQ L ^ z) (by ring))
  have ht : l * scaleMu L * (-S - -2*S) = c * L := by
    rw [show -S - -2*S = S by ring]
    unfold S duration
    rw [growth_eq,mul_div_cancel₀ _ hh.ne']
  have hs : Real.exp (c * L) * ρ (-2*S) = ρ (-S) := by
    rw [← ht]
    exact radius_shift _ _ _ _
  have hb := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ ρ (-2*S) from (radius_pos hr₀ _ _).le)
  rw [mul_assoc (scaleQ L ^ (-(1/3):ℝ)),hs] at hb
  have hr' : ρ (-S) ≤ ρ r := radius_mono hh.le hr₀ hr
  linarith only [hb,mul_le_mul_of_nonneg_left hr' (Real.rpow_nonneg hq.le (-(1/3):ℝ))]

end GsqgSingular.Hyperplane
