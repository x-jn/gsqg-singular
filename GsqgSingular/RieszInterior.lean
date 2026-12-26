/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszOddImage
public import GsqgSingular.RieszInstability
public import GsqgSingular.BandDifference

@[expose] public section

/-!
# Simultaneous growth down to the first lattice point

The same steady profile works for every integer in the chosen interval.
The positive growth rate is comparable to the square of the scaled
wave number, uniformly as the period tends to infinity.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology
namespace GsqgSingular.Riesz
open Band (Scales Bump density m kc oddLow oddHigh Klo Khi gap)

variable {α δ L k b ε R : ℝ} {n : ℤ} {φ : ℝ → ℝ}

theorem odd_uniform (s : Scales (α-1) R ε) :
    ∀ᶠ L : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ*L = 2*π → ∀ n : ℤ, 0 < δ*n →
      2 * (oddPrice α * δ^(α+1)) < oddLow (α-1) R / 2 * (δ*n)^2 := by
  have hs := s.exponent.1
  have hd : Tendsto (fun L : ℝ => 2*π/L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have ht := (hd.rpow_const (Or.inr hs.le)).const_mul (2*oddPrice α)
  rw [zero_rpow hs.ne',mul_zero] at ht
  have hc := half_pos (Band.oddLow_pos s.exponent s.Rpos)
  filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually (gt_mem_nhds hc)]
    with L hL hsmall
  intro δ hδ hper n hk
  have he : δ = 2*π/L := (eq_div_iff hL.ne').mpr hper
  change 2*oddPrice α*(2*π/L)^(α-1) < oddLow (α-1) R / 2 at hsmall
  rw [← he] at hsmall
  have hn' : (0:ℝ) < n := pos_of_mul_pos_right hk hδ.le
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show (1:ℤ) ≤ n from
    Int.add_one_le_iff.mpr (Int.cast_pos.mp hn'))
  have hlo : δ ≤ δ*n := le_mul_of_one_le_right hδ.le hn
  have hpow : δ^(α+1) = δ^(α-1)*δ^2 := by
    rw [← rpow_two,← rpow_add hδ]
    congr 1
    ring
  rw [hpow,← mul_assoc,← mul_assoc]
  exact (mul_lt_mul_of_pos_right hsmall (sq_pos_of_pos hδ)).trans_le
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hlo 2) hc.le)

theorem interior_rates (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (hb : 0 < b) (hband : b < kc (density φ) (α-1) 0) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ L : ℝ in atTop,
      ∀ δ : ℝ, 0 < δ → δ*L = 2*π → ∀ n : ℤ, δ*n ∈ Ioc 0 b →
      let k := δ*n
      let P := periodicWeak (density φ) α L k
      SimpleGrowth (density φ) P ∧
        ∀ a x y, 0 < a → x ≠ 0 → P a x y → a^2 ∈ Icc (c*k^2) (C*k^2) := by
  have hm := Band.m_below s p.profile (le_refl 0) hb.le hband
  have hj := half_pos (neg_pos.mpr hm)
  have hl := half_pos (Band.oddLow_pos s.exponent s.Rpos)
  have hh := Band.oddHigh_pos s
  have hg := s.gap_pos
  let c := -m (density φ) (α-1) b 0 / 2 * (oddLow (α-1) R / 2)
  let C := gap (α-1) R * (oddHigh (α-1) + oddLow (α-1) R / 2)
  refine ⟨c,mul_pos hj hl,C,mul_pos hg (add_pos hh hl),?_⟩
  have ht := (imageCost_limit ha).const_mul 2
  rw [mul_zero] at ht
  have hd := Band.d_pos s.exponent
  filter_upwards [eventually_gt_atTop (10*π),ht.eventually (gt_mem_nhds hd),
    ht.eventually (gt_mem_nhds hj),odd_uniform s] with L hL h₂ h₃ he
  intro δ hδ hper n hn k P
  have hk : 0 < k := hn.1
  have hn' : n ≠ 0 := by rintro rfl; simp at hn
  have hw := he δ hδ hper n hn.1
  have h₀ : 2*(oddPrice α*δ^(α+1)) < oddLow (α-1) R / 2 * k^2 := hw
  have h₁ : 2*(oddPrice α*δ^(α+1)) < Klo (α-1) R k 0 := by
    unfold Klo
    linarith only [h₀,mul_pos hl (sq_pos_of_pos hk)]
  have hs : m (density φ) (α-1) k 0 ≤ m (density φ) (α-1) b 0 := by
    rcases (show k ≤ b from hn.2).eq_or_lt with h|h
    · rw [h]
    exact (Band.m_frequency_strict s p.profile ⟨le_rfl,by positivity⟩ hk.le h
      (hband.trans (Band.kc_lt s p.profile le_rfl)).le).le
  have h₄ : 2*imageCost α L < -m (density φ) (α-1) k 0 := by
    linarith only [hm,hs,h₃]
  obtain ⟨H,G⟩ := small_growth_rates s p.profile hk (hn.2.trans_lt hband)
    (odd_small ha hu hL hδ hper hn' s p)
    (image_small ha hu hL hδ hper hn' s p (by norm_num : |(2:ℝ)-1| ≤ 1))
    h₁ h₂ h₄
  refine ⟨H,fun a x y h₅ h₆ h₇ => ?_⟩
  obtain ⟨hlow,hhigh⟩ := G a x y h₅ h₆ h₇
  constructor
  · refine le_trans ?_ hlow
    unfold c
    rw [mul_assoc]
    exact mul_le_mul (by linarith only [hs,h₃])
      (by unfold Klo; linarith only [h₀]) (mul_nonneg hl.le (sq_nonneg _)) (sub_pos.mpr h₄).le
  · refine le_trans hhigh ?_
    unfold C
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by unfold Khi; linarith only [h₀]) hg.le

end GsqgSingular.Riesz
