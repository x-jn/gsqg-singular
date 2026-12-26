/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfileGain

@[expose] public section

/-!
# Physical bounds for the clock of the weighted estimate
-/

noncomputable section
open Set Filter Real

namespace GsqgSingular.EarlyProfile

open MovingFrame (Frame Mat)
open TimeChange (speed longitudinal freq)
open FirstStretch (Box dot_bound unit_norm)
open StripTimes (exponent nextScale power_absorbed q q_pos)

variable {T P c C τ l L Q α f S t lo hi : ℝ} {N : ℝ → Mat} {F : Frame T N} {b : ℝ → ℝ}

theorem strain_continuous (F : Frame T N) (hS : S ≤ T) (hN : ContinuousOn N (Icc 0 T)) :
    ContinuousOn (longitudinal F) (Icc 0 S) := by
  have he : ContinuousOn F.e (Icc 0 T) := HasDerivWithinAt.continuousOn F.de
  have hu := hN.clm_apply he
  exact ((he.fst.mul hu.fst).add (he.snd.mul hu.snd)).mono (Icc_subset_Icc_right hS)

theorem strain_bound (hD : TimeChange.Data T P c C τ l L Q F b)
    (hC : 4*C ≤ Q) (hN : Box (N t) (C*P)) (ht : t ∈ Icc 0 T) :
    |longitudinal F t| ≤ Q^3 := by
  have hp := zero_lt_one.trans_le hD.scale
  have h := unit_norm (F.unit _ ht)
  have hu := ((N t).le_opNorm (F.e t)).trans (mul_le_of_le_one_right (norm_nonneg _) h)
  refine (dot_bound _ _).trans ((mul_le_mul (mul_le_of_le_one_right zero_le_two h)
    (hu.trans hN.opNorm) (norm_nonneg _) zero_le_two).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hC hp.le,hD.height]

theorem clock_size :
    ∀ᶠ l : ℝ in atTop, ∀ S : ℝ, S ≤ nextScale l ^ 40 →
      l^2 * (1+2*S) ≤ q l := by
  filter_upwards [eventually_ge_atTop (1:ℝ), power_absorbed 3 52 zero_lt_one] with l hl he
  have hp := zero_lt_one.trans_le hl
  rw [Real.rpow_one, show (52:ℝ) = ((52:ℕ):ℝ) by norm_num,Real.rpow_natCast] at he
  intro S h
  have hn : nextScale l ^ 40 = l ^ 50 := by
    rw [nextScale,← Real.rpow_mul_natCast hp.le,
      show (5/4:ℝ)*((40:ℕ):ℝ) = ((50:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  rw [hn] at h
  have hi : 1 ≤ l^50 := one_le_pow₀ hl
  refine le_trans (mul_le_mul_of_nonneg_left (show 1+2*S ≤ 3*l^50 by linarith)
    (sq_nonneg l)) ?_
  convert he using 1
  ring

theorem clock_budget (hQ : 1 ≤ Q) (h : l^2*(1+2*S) ≤ Q) :
    l^2*(1+2*Q^3*S) ≤ Q^4 := by
  have hq : 1 ≤ Q^3 := one_le_pow₀ hQ
  calc
    _ ≤ l^2 * (Q^3 + 2*Q^3*S) :=
      mul_le_mul_of_nonneg_left (add_le_add hq le_rfl) (sq_nonneg l)
    _ = l^2 * (1+2*S) * Q^3 := by ring
    _ ≤ Q * Q^3 := mul_le_mul_of_nonneg_right h (zero_le_one.trans hq)
    _ = _ := by ring

def frequencyExponent (C hi lo : ℝ) := 2 + 2*C + hi + lo⁻¹

theorem ratio_floor (hD : TimeChange.Data T P c C τ l L Q F b)
    (hlo : 0 < lo) (hf : f ∈ Icc lo hi) (hC : 1 ≤ C) (hl : 1 ≤ l)
    (hS : S ∈ Icc 0 T) (hQ : 1 ≤ Q) (ha : 0 < α)
    (hjoin : TimeChange.freq f T F.g S = Q ^ StripTimes.exponent α) (ht : t ∈ Icc 0 S) :
    1 ≤ exp (frequencyExponent C hi lo*l) * stretchRatio S f F t := by
  have ht' := Icc_subset_Icc_right hS.2 ht
  have ht0 := hS.1.trans hS.2
  have hT := F.positive T (right_mem_Icc.mpr ht0)
  have h₁ := hD.growth 0 (left_mem_Icc.mpr ht0) t ht'
  rw [F.g_zero] at h₁
  have he := (TimeChange.freq_range hlo hf.1 hf.2 hC hl hT hD.size (F.positive _ ht')
    h₁ (hD.growth t ht' T (right_mem_Icc.mpr ht'.2))).2
  have hpow := Real.one_le_rpow hQ (show 0 ≤ StripTimes.exponent α by unfold StripTimes.exponent; positivity)
  have hp := TimeChange.freq_pos (hlo.trans_le hf.1) hT (F.positive _ ht')
  rw [stretchRatio,hjoin,← mul_div_assoc,le_div_iff₀ hp,one_mul]
  exact he.trans (le_mul_of_one_le_right (exp_pos _).le hpow)

end GsqgSingular.EarlyProfile
