/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.MonotoneBandBounds
public import GsqgSingular.MonotoneBandCommon

@[expose] public section

/-!
# Comparison constants independent of q on [q₀,1)

Keep the factor d(q) visible in the derivative estimates. The
frequency cutoff and every remaining constant are independent of the
chosen exponent and the strip profile.
-/

noncomputable section
open Set MeasureTheory Real
namespace GsqgSingular.Band

variable {q₀ q R ε₀ ε k B c C : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

def weightFloor (c : ℝ) := min (3/4) c
def weightCeiling (C R : ℝ) := max (5/4) (C * R ^ 2)
def ratioCeiling (c C : ℝ) := 2 + C / c
def costCeiling (C R : ℝ) := 4 * C + 8*C*R^2 / 3

namespace CommonScales

variable (w : CommonScales q₀ R ε₀ c C) (hq : q ∈ Ico q₀ 1)

include w hq

theorem exponent : q ∈ Ioo (0:ℝ) 1 :=
  (w.scales q hq ε₀ ⟨w.width,le_rfl⟩).exponent

theorem lower_pos : 0 < q₀ :=
  (w.scales q₀ ⟨le_rfl,hq.1.trans_lt hq.2⟩ ε₀ ⟨w.width,le_rfl⟩).exponent.1

theorem weight_low : weightFloor c ≤ omegaLow q R := by
  have hd := d_pos (w.exponent hq)
  exact min_le_min le_rfl ((le_div_iff₀ hd).mpr (w.odd_lower q hq))

theorem weight_high : omegaHigh q R ≤ weightCeiling C R := by
  have hd := d_pos (w.exponent hq)
  apply max_le_max le_rfl
  rw [div_le_iff₀ hd]
  linarith only [mul_le_mul_of_nonneg_right (w.odd_upper q hq) (sq_nonneg R)]

theorem ratio_high : ratioK q R ≤ ratioCeiling c C := by
  have hd := d_pos (w.exponent hq)
  have ho := (mul_pos w.low hd).trans_le (w.odd_lower q hq)
  apply add_le_add le_rfl
  rw [div_le_div_iff₀ ho w.low]
  linarith only [mul_le_mul_of_nonneg_right (w.odd_upper q hq) w.low.le,
    mul_le_mul_of_nonneg_left (w.odd_lower q hq) w.high.le]

theorem cost_high : evenCost q R ≤ costCeiling C R * d q := by
  have s := w.scales q hq ε₀ ⟨w.width,le_rfl⟩
  have hd := d_pos s.exponent
  have hC := w.high
  have ht : 8*oddHigh q*d q/gap q R ≤ 8*C*d q/3 := by
    rw [div_le_div_iff₀ s.gap_pos (by norm_num : (0:ℝ) < 3)]
    linarith only [mul_le_mul_of_nonneg_right (w.odd_upper q hq) hd.le,
      mul_le_mul_of_nonneg_left s.gap_large (mul_pos hC hd).le]
  have hu : R ^ (2-q) ≤ R ^ 2 :=
    (rpow_le_rpow_of_exponent_le s.large.le (sub_le_self (2:ℝ) s.exponent.1.le)).trans_eq
      (rpow_two _)
  have h₁ := mul_le_mul ht hu (rpow_nonneg s.Rpos.le _) (by positivity)
  have h₂ := mul_le_mul (w.even_upper q hq) s.exponent.2.le s.exponent.1.le (mul_pos hC hd).le
  unfold evenCost oddCost costCeiling
  linarith only [h₁,h₂]

theorem D_kernel (hε : ε ∈ Ioc 0 ε₀) (hk : 0 < k) (hr : k ≤ R)
    {u : ℝ × ℝ} (hu : u.1 ∈ I ε ∧ u.2 ∈ I ε) :
    2 * c * q₀ * d q * k ^ (q-1) ≤ gainRate q k 2 u ∧
      gainRate q k 2 u ≤ 2 * C * d q * k ^ (q-1) := by
  have s := w.scales q hq ε hε
  have hd := d_pos s.exponent
  have hp := rpow_nonneg hk.le (q-1)
  have h := D_deriv_kernel_bounds s hk hr hu
  have h₁ := mul_le_mul (w.even_lower q hq) hq.1 (w.lower_pos hq).le
    (slope_pos s.exponent R).le
  have h₂ := mul_le_mul (w.even_upper q hq) s.exponent.2.le s.exponent.1.le
    (mul_pos w.high hd).le
  exact ⟨by linarith only [h.1,mul_le_mul_of_nonneg_right h₁ hp],
    by linarith only [h.2,mul_le_mul_of_nonneg_right h₂ hp]⟩

theorem K_kernel (hε : ε ∈ Ioc 0 ε₀) (hk : 0 < k) (hr : k ≤ R)
    {u : ℝ × ℝ} (hu : u.1 ∈ I ε ∧ u.2 ∈ I ε) :
    2 * c * d q * k ≤ gainRate q k 0 u ∧ gainRate q k 0 u ≤ 2 * C * d q * k := by
  have h := K_deriv_kernel_bounds (w.scales q hq ε hε) hk hr hu
  exact ⟨by linarith only [h.1,mul_le_mul_of_nonneg_right (w.odd_lower q hq) hk.le],
    by linarith only [h.2,mul_le_mul_of_nonneg_right (w.odd_upper q hq) hk.le]⟩

theorem cutoff (hε : ε ∈ Ioc 0 ε₀) (p : Profile ε ν) (hB : 0 ≤ B) :
    3/4 / (2 * C * d q) * kc ν q B ^ (1-q) ≤ -derivWithin (kc ν q) (Ici 0) B ∧
    -derivWithin (kc ν q) (Ici 0) B ≤ 5/4 / (c * q₀ * d q) * kc ν q B ^ (1-q) := by
  have s := w.scales q hq ε hε
  have hd := d_pos s.exponent
  have h := kc_derivWithin_bounds_nonneg s p hB
  have hp := rpow_nonneg (kc_nonneg ν q B) (1-q)
  have hl := mul_le_mul (w.even_lower q hq) hq.1 (w.lower_pos hq).le
    (slope_pos s.exponent R).le
  have hu := mul_le_mul (w.even_upper q hq) s.exponent.2.le s.exponent.1.le
    (mul_pos w.high hd).le
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
      (by norm_num : (0:ℝ) ≤ 3/4) (mul_pos (mul_pos zero_lt_two
        (L_pos s.exponent zero_lt_one 0)) s.exponent.1) ?_) hp) h.1
    linarith only [hu]
  refine h.2.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
    (by norm_num : (0:ℝ) ≤ 5/4) (mul_pos (mul_pos w.low (w.lower_pos hq)) hd) ?_) hp)
  linarith only [hl]

theorem shear_rate (hε : ε ∈ Ioc 0 ε₀) (p : Profile ε ν)
    (hk : 0 < k) (hB : 0 ≤ B) (hc : k ≤ kc ν q B) :
    3/4 * ((-m ν q k B) / (2 * ratioCeiling c C)) -
      5/2 * (weightCeiling C R * omegaBand q k B)
        ≤ phaseShear (w.scales q hq ε hε) p k B ∧
    phaseShear (w.scales q hq ε hε) p k B ≤
      5/4 * (2 * ratioCeiling c C * (-m ν q k B)) -
      3/4 * (weightFloor c * omegaBand q k B) := by
  have s := w.scales q hq ε hε
  have h := phaseShear_bounds s p hk hB hc
  have hm := neg_nonneg.mpr (active_m_nonpos s p hk hB hc)
  have ho := (omegaBand_pos s hk hB).le
  have h₁ := div_le_div_of_nonneg_left hm (mul_pos zero_lt_two (ratioK_pos s))
    (mul_le_mul_of_nonneg_left (w.ratio_high hq) zero_le_two)
  have h₂ := mul_le_mul_of_nonneg_right (w.ratio_high hq) hm
  exact ⟨by linarith only [h.1,h₁,mul_le_mul_of_nonneg_right (w.weight_high hq) ho],
    by linarith only [h.2,h₂,mul_le_mul_of_nonneg_right (w.weight_low hq) ho]⟩

theorem frequency_rate (hε : ε ∈ Ioc 0 ε₀) (p : Profile ε ν)
    (hk : 0 < k) (hB : 0 ≤ B) (hc : k ≤ kc ν q B) :
    c * d q * (2*k) * ((-m ν q k B) / (2 * ratioCeiling c C)) -
        costCeiling C R * d q * k ^ (q-1) * (weightCeiling C R * omegaBand q k B)
      ≤ phaseFrequency (w.scales q hq ε hε) p k B ∧
    phaseFrequency (w.scales q hq ε hε) p k B ≤
      C * d q * (2*k) * (2 * ratioCeiling c C * (-m ν q k B)) -
        c * d q * (q₀ * k ^ (q-1)) * (weightFloor c * omegaBand q k B) := by
  have s := w.scales q hq ε hε
  have h := phaseFrequency_bounds s p hk hB hc
  have hm := neg_nonneg.mpr (active_m_nonpos s p hk hB hc)
  have ho := (omegaBand_pos s hk hB).le
  have hr := ratioK_pos s
  have hr' := hr.trans_le (w.ratio_high hq)
  have h₁ := div_le_div_of_nonneg_left hm (mul_pos zero_lt_two hr)
    (mul_le_mul_of_nonneg_left (w.ratio_high hq) zero_le_two)
  have hk₂ := (mul_pos zero_lt_two hk).le
  have hd := d_pos s.exponent
  have hp := rpow_nonneg hk.le (q-1)
  have h₃ := (evenCost_pos s).le.trans (w.cost_high hq)
  have h₄ := mul_nonneg (lt_min (by norm_num : (0:ℝ) < 3/4) w.low).le ho
  have h₅ := mul_nonneg (omegaHigh_pos s).le ho
  constructor
  · refine le_trans (sub_le_sub ?_ ?_) h.1
    · exact mul_le_mul (mul_le_mul_of_nonneg_right (w.odd_lower q hq) hk₂) h₁
        (div_nonneg hm (mul_pos zero_lt_two hr').le)
        (mul_nonneg (oddLow_pos s.exponent s.Rpos).le hk₂)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (w.cost_high hq) hp)
      (mul_le_mul_of_nonneg_right (w.weight_high hq) ho) h₅ (mul_nonneg h₃ hp)
  refine h.2.trans (sub_le_sub ?_ ?_)
  · exact mul_le_mul (mul_le_mul_of_nonneg_right (w.odd_upper q hq) hk₂)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (w.ratio_high hq) zero_le_two) hm)
      (mul_nonneg (mul_pos zero_lt_two hr).le hm) (mul_nonneg (mul_pos w.high hd).le hk₂)
  exact mul_le_mul (mul_le_mul (w.even_lower q hq) (mul_le_mul_of_nonneg_right hq.1 hp)
    (mul_nonneg (w.lower_pos hq).le hp) (slope_pos s.exponent R).le)
    (mul_le_mul_of_nonneg_right (w.weight_low hq) ho) h₄
    (mul_nonneg (slope_pos s.exponent R).le (mul_nonneg s.exponent.1.le hp))

end CommonScales
end GsqgSingular.Band
