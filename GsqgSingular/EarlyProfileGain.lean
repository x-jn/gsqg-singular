/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfileFrame

@[expose] public section

/-!
# The gain in the weighted kernel estimate

In the clock of ep:weights only p times the auxiliary integral is
bounded by Q⁴. The ratio bound on p alone need not bound that product
by l². We retain the factor Q⁵ from the vertical weights.
-/

noncomputable section
open Set Filter Real

namespace GsqgSingular.EarlyProfile

open MovingFrame (Frame Mat)
open TimeChange (speed longitudinal freq)
open StripTimes (exponent exponent_mul)

variable {T P c C τ l L Q α f S t π₀ : ℝ} {N : ℝ → Mat} {F : Frame T N} {b : ℝ → ℝ}

def stretchRatio (S f : ℝ) (F : Frame T N) (r : ℝ) :=
  TimeChange.freq f T F.g S / TimeChange.freq f T F.g r

theorem ratio_clock (hD : TimeChange.Data T P c C τ l L Q F b) (hf : 0 < f)
    (hS : S ∈ Icc 0 T) :
    let p := stretchRatio S f F
    p S = 1 ∧
    (∀ r ∈ Icc 0 S, 0 < p r) ∧
    (∀ r ∈ Icc 0 S, HasDerivWithinAt p (2*longitudinal F r*p r) (Icc 0 S) r) ∧
    (∀ r ∈ Icc 0 S, ∀ s ∈ Icc r S, p r / p s ≤ l^2) := by
  obtain ⟨hp,hd,hr⟩ := frame_frequency hD hf hS
  have hpS := hp S (right_mem_Icc.mpr hS.1)
  refine ⟨div_self hpS.ne',fun r hs => div_pos hpS (hp _ hs),?_,?_⟩
  · intro r hs
    have hn := hp r hs
    refine ((hasDerivWithinAt_const r (Icc 0 S) (TimeChange.freq f T F.g S)).fun_div
      (hd _ hs) hn.ne').congr_deriv ?_
    unfold stretchRatio
    field_simp
    ring
  intro r hs s ht
  have hpr := hp _ hs
  have hps := hp s (Icc_subset_Icc_left hs.1 ht)
  change (TimeChange.freq f T F.g S / TimeChange.freq f T F.g r) / (TimeChange.freq f T F.g S / TimeChange.freq f T F.g s) ≤ l^2
  field_simp
  simpa only [mul_comm] using hr r hs s ht

theorem weighted_gain {H w : ℝ}
    (ha : 1 < α) (hb : α < 2) (hQ : 1 ≤ Q) (hf : 0 < f) (hf' : f ≤ Q)
    (hH : 0 ≤ H) (hH' : H ≤ Q^3) (hw : 0 < w)
    (hπ : 1 ≤ π₀) (hK : (Q ^ StripTimes.exponent α / w) * π₀ ≤ Q^4) :
    H * (f / w) ^ (α/2) * (Q^5 * π₀)^(α-1) ≤ Q ^ (-992:ℝ) := by
  have ha' := zero_lt_one.trans ha
  have hq := zero_lt_one.trans_le hQ
  have hp := zero_lt_one.trans_le hπ
  have hN : 1 ≤ Q^5 * π₀ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hQ) hπ
  have hx : f/w * (Q^5 * π₀) ≤ Q^(10:ℝ)/Q ^ StripTimes.exponent α := by
    rw [le_div_iff₀ (by positivity), show (10:ℝ) = ((10:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    calc
      _ = f * Q^5 * ((Q ^ StripTimes.exponent α / w) * π₀) := by ring
      _ ≤ Q * Q^5 * Q^4 := mul_le_mul (mul_le_mul_of_nonneg_right hf' (by positivity))
        hK (by positivity) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ H * (f/w)^(α/2) * (Q^5*π₀)^(α/2) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN (by linarith))
        (by positivity)
    _ = H * (f/w * (Q^5*π₀))^(α/2) := by
      rw [mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
    _ ≤ Q^3 * (Q^(10:ℝ)/Q ^ StripTimes.exponent α)^(α/2) :=
      mul_le_mul hH' (Real.rpow_le_rpow (by positivity) hx (by positivity))
        (by positivity) (by positivity)
    _ = Q^(3:ℝ) * (Q^((10:ℝ)*(α/2)) / Q^(1005:ℝ)) := by
      rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hq.le,
        ← Real.rpow_mul hq.le, exponent_mul ha']
      norm_num
    _ = Q ^ (3+(10*(α/2)-1005)) := by
      rw [← Real.rpow_sub hq, ← Real.rpow_add hq]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hQ (by linarith)

theorem frame_gain (ha : 1 < α) (hb : α < 2)
    (hD : TimeChange.Data T P c C τ l L Q F b)
    (hQ : 1 ≤ Q) (hf : 0 < f) (hf' : f ≤ Q)
    (hS : S ∈ Icc 0 T) (hjoin : TimeChange.freq f T F.g S = Q ^ StripTimes.exponent α)
    (ht : t ∈ Icc 0 S) (hπ : 1 ≤ π₀) (hK : stretchRatio S f F t * π₀ ≤ Q^4) :
    speed α (Q*P) T F.g t * (Q^5 * π₀)^(α-1) ≤ Q ^ (-992:ℝ) := by
  have hq := zero_lt_one.trans_le hQ
  have hp := zero_lt_one.trans_le hD.scale
  have hT := F.positive T (right_mem_Icc.mpr (hS.1.trans hS.2))
  have ht' := F.positive t (Icc_subset_Icc_right hS.2 ht)
  rw [TimeChange.speed_eq _ _ hf hT ht']
  rw [stretchRatio,hjoin] at hK
  exact weighted_gain ha hb hQ hf hf' (mul_pos hq hp).le hD.height
    (TimeChange.freq_pos hf hT ht') hπ hK

end GsqgSingular.EarlyProfile
