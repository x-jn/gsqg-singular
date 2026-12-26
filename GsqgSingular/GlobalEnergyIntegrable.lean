/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.GlobalEnergyFiniteTime

@[expose] public section

/-!
# Energy comparison with an integrable residual bound

The integrating factor applies to √(E+ε²). The one-sided fundamental
theorem uses an integrable majorant of its derivative on an open time
interval. No derivative of the residual primitive is needed.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology
namespace GsqgSingular.GlobalEnergy

variable {S t κ : ℝ} {b F : ℝ → ℝ}

theorem sqrt_integrable (hS : 0 ≤ S) (hκ : 0 ≤ κ)
    (hF : ContinuousOn F (Icc 0 S)) (hb : IntegrableOn b (Icc 0 S))
    (hn : ∀ r ∈ Icc 0 S, 0 ≤ F r) (hbn : ∀ r ∈ Ioo 0 S, 0 ≤ b r)
    (hd : ∀ r ∈ Ioo 0 S, ∃ D, HasDerivAt F D r ∧
      D ≤ 2 * κ * F r + 2 * b r * √(F r)) :
    √(F S) ≤ (√(F 0) + ∫ r in (0 : ℝ)..S, b r) * Real.exp (κ * S) := by
  let H (x : ℝ) := Real.exp (-(κ * x))
  rw [← div_le_iff₀ (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg]
  apply le_of_forall_pos_le_add
  intro ε hε
  let Y (x : ℝ) := √(F x + ε^2) * H x
  have hH : Continuous H := by unfold H; fun_prop
  have hY : ContinuousOn Y (Icc 0 S) :=
    (hF.add continuousOn_const).sqrt.mul hH.continuousOn
  have hD (x : ℝ) (hx : x ∈ Ioo 0 S) : HasDerivAt Y (deriv Y x) x ∧ deriv Y x ≤ b x := by
    obtain ⟨D,hD,hbound⟩ := hd x hx
    have h₀ := hn x (Ioo_subset_Icc_self hx)
    have h₁ := hbn x hx
    have hp := add_pos_of_nonneg_of_pos h₀ (sq_pos_of_pos hε)
    have hreg : D / (2 * √(F x + ε^2)) ≤ κ * √(F x + ε^2) + b x := by
      apply (div_le_iff₀ (mul_pos two_pos (Real.sqrt_pos.2 hp))).mpr
      have h₂ := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (a := F x) (sq_nonneg ε)) hκ
      have h₃ := mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right (a := F x) (sq_nonneg ε))) h₁
      have h₄ := congrArg (κ * ·) (Real.sq_sqrt hp.le)
      linarith only [hbound,h₂,h₃,h₄]
    have hH' : HasDerivAt H (-κ * H x) x := by
      convert ((hasDerivAt_id' x).const_mul κ).neg.exp using 1
      simp [H, mul_comm]
    have hy := ((hD.add_const (ε^2)).sqrt hp.ne').mul hH'
    refine ⟨hy.differentiableAt.hasDerivAt, ?_⟩
    apply le_trans _ (mul_le_of_le_one_right h₁
      (show H x ≤ 1 from Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hκ hx.1.le))))
    refine hy.deriv.trans_le ?_
    linarith only [mul_le_mul_of_nonneg_right hreg (show 0 ≤ H x from (Real.exp_pos _).le)]
  have hi := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hS hY
    (g' := deriv Y) (fun x hx => (hD x hx).1.hasDerivWithinAt) hb (fun x hx => (hD x hx).2)
  have h₀ : √(F 0 + ε^2) ≤ √(F 0) + ε := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith only [Real.sq_sqrt (hn 0 (left_mem_Icc.mpr hS)),
      mul_nonneg (Real.sqrt_nonneg (F 0)) hε.le]
  have hs := mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (a := F S) (sq_nonneg ε)))
    (show 0 ≤ H S from (Real.exp_pos _).le)
  have hH₀ : H 0 = 1 := by simp [H]
  simp only [Y, hH₀, mul_one] at hi
  change √(F S) * H S ≤ _
  linarith only [hi,h₀,hs]


/-- An integrating factor followed by a first-contact argument. -/
theorem bootstrap_integrable (hκ : 0 ≤ κ)
    (hF : ContinuousOn F (Icc 0 S)) (hb : IntegrableOn b (Icc 0 S))
    (hn : ∀ r ∈ Icc 0 S, 0 ≤ F r) (hbn : ∀ r ∈ Icc 0 S, 0 ≤ b r)
    (hd : ∀ r ∈ Ioo 0 S, √(F r) ≤ 1 →
      ∃ D, HasDerivAt F D r ∧ D ≤ 2 * κ * F r + 2 * b r * √(F r))
    (hsmall : (√(F 0) + ∫ r in (0 : ℝ)..S, b r) * Real.exp (κ * S) < 1)
    (ht : t ∈ Icc 0 S) :
    √(F t) ≤ (√(F 0) + ∫ r in (0 : ℝ)..S, b r) * Real.exp (κ * S) := by
  have hS := ht.1.trans ht.2
  have hc (u : ℝ) (hu : u ∈ Icc 0 S) (h : ∀ r ∈ Ioo 0 u, √(F r) ≤ 1) :
      √(F u) ≤ (√(F 0) + ∫ r in (0 : ℝ)..S, b r) * Real.exp (κ * S) := by
    have hi : Icc 0 u ⊆ Icc 0 S := fun _ hr => ⟨hr.1, hr.2.trans hu.2⟩
    have ho : Ioo 0 u ⊆ Ioo 0 S := fun _ hr => ⟨hr.1, hr.2.trans_le hu.2⟩
    have hx := sqrt_integrable hu.1 hκ (hF.mono hi) (hb.mono_set hi)
      (fun x hr => hn x (hi hr)) (fun x hr => hbn x (hi (Ioo_subset_Icc_self hr)))
      (fun x hr => hd x (ho hr) (h x hr))
    have hb' : IntervalIntegrable b volume 0 S := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hS]
      exact hb
    have hi₂ := intervalIntegral.integral_mono_interval le_rfl hu.1 hu.2 (f := b)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hr
        exact hbn x (Ioc_subset_Icc_self hr)) hb'
    exact hx.trans (mul_le_mul (add_le_add le_rfl hi₂)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 hκ)) (Real.exp_pos _).le
      (add_nonneg (Real.sqrt_nonneg _) (intervalIntegral.integral_nonneg hS hbn)))
  apply hc t ht
  intro r hr
  by_contra! hgt
  let Y := {x ∈ Icc 0 S | 1 ≤ √(F x)}
  have hy : IsClosed Y := isClosed_Icc.isClosed_le continuousOn_const hF.sqrt
  have hy' : IsCompact Y := isCompact_Icc.of_isClosed_subset hy (fun _ hx => hx.1)
  obtain ⟨u,hu⟩ := hy'.exists_isLeast ⟨r, ⟨hr.1.le, hr.2.le.trans ht.2⟩, hgt.le⟩
  have hs := hc u hu.1.1 (by
    intro x hx
    exact le_of_not_ge fun he => (not_le_of_gt hx.2)
      (hu.2 (show x ∈ Y from ⟨⟨hx.1.le, hx.2.le.trans hu.1.1.2⟩, he⟩)))
  exact (not_lt_of_ge hu.1.2) (hs.trans_lt hsmall)


end GsqgSingular.GlobalEnergy
