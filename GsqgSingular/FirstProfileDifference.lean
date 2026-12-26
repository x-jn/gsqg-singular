/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelProfile

@[expose] public section

/-!
# Supremum estimates and linearization in the level variables

The singular operator will be evaluated strictly inside the plateau.
This makes a uniform scalar remainder estimate sufficient for the
matrix. Only the first derivative in the vertical label is needed.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set Filter MeasureTheory GraphLevel

variable {p g h : ℝ → ℝ} {Y a b R B d D : ℝ}

theorem mismatch {x y : ℝ} (h : ¬ (Y < x ↔ Y < y)) :
    |x-Y| ≤ |x-y| := by
  by_cases hx : Y < x
  · have hy : y ≤ Y := not_lt.mp (fun hy => h (iff_of_true hx hy))
    exact (abs_of_pos (sub_pos.mpr hx)).trans_le
      ((sub_le_sub_left hy _).trans (le_abs_self _))
  · have hy : Y < y := of_not_not (fun hy => h (iff_of_false hx hy))
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt hx)),abs_of_nonpos
      (sub_nonpos.mpr ((le_of_not_gt hx).trans hy.le))]
    linarith

theorem comparison (hg : Integrable ({y | Y < g y}.indicator p))
    (hh : Integrable ({y | Y < h y}.indicator p)) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hc : ∀ y, p y ≠ 0 → ¬ (Y < g y ↔ Y < h y) → |y-a| ≤ R ∧ |p y| ≤ B) :
    |profile p g Y - profile p h Y| ≤ 2*B*R := by
  let D := fun y => {y | Y < g y}.indicator p y - {y | Y < h y}.indicator p y
  have hD y (hy : D y ≠ 0) : |y-a| ≤ R ∧ |D y| ≤ B := by
    have hp : p y ≠ 0 := fun hp => hy (by simp [D,indicator,hp])
    have hm : ¬ (Y < g y ↔ Y < h y) := fun he => hy (by simp [D,indicator,he])
    have hc' := hc y hp hm
    refine ⟨hc'.1,?_⟩
    by_cases h₁ : Y < g y <;> by_cases h₂ : Y < h y <;>
      simp [D,indicator,h₁,h₂,hB,hc'.2]
  have hz : ∀ y ∉ Icc (a-R) (a+R), D y = 0 := by
    intro y hy
    by_contra hn
    have h := abs_le.mp (hD y hn).1
    exact hy ⟨by linarith,by linarith⟩
  unfold profile
  rw [← integral_sub hg hh,← Real.norm_eq_abs]
  change ‖∫ y, D y‖ ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine (norm_setIntegral_le_of_norm_le_const (C := B) measure_Icc_lt_top ?_).trans_eq ?_
  · intro y _
    by_cases h : D y = 0
    · simpa [h] using hB
    · exact (hD y h).2
  · rw [Real.volume_real_Icc_of_le (by linarith)]
    ring

theorem translated_integrable (hp : Integrable p) (Y a : ℝ) :
    Integrable ({y | Y < y + a}.indicator p) := by
  have he : {y | Y < y + a} = Ioi (Y-a) := by ext x; exact sub_lt_iff_lt_add.symm
  rw [he]
  exact hp.indicator measurableSet_Ioi

theorem translation (hp : Integrable p) (Y a : ℝ) :
    profile p (fun y => y+a) Y - profile p id Y = ∫ y in Y-a..Y, p y := by
  have he : {y | Y < y + a} = Ioi (Y-a) := by ext x; exact sub_lt_iff_lt_add.symm
  unfold profile
  change (∫ y, {y | Y < y + a}.indicator p y) - (∫ y, (Ioi Y).indicator p y) = _
  rw [he,integral_indicator measurableSet_Ioi,integral_indicator measurableSet_Ioi]
  exact intervalIntegral.integral_Ioi_sub_Ioi' hp.integrableOn hp.integrableOn

theorem translation_remainder (hp : Integrable p) (hD : 0 ≤ D)
    (hl : ∀ y, |p y - p Y| ≤ D*|y-Y|) (a : ℝ) :
    |profile p (fun y => y+a) Y - profile p id Y - p Y * a| ≤ D*|a|^2 := by
  have he : p Y * a = ∫ _ in Y-a..Y, p Y := by
    rw [intervalIntegral.integral_const,smul_eq_mul]
    ring
  rw [translation hp,he,← intervalIntegral.integral_sub hp.intervalIntegrable
    intervalIntegrable_const,← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := D*|a|) ?_).trans_eq ?_
  · intro y hy
    rw [Real.norm_eq_abs]
    refine (hl y).trans (mul_le_mul_of_nonneg_left ?_ hD)
    have hy := mem_uIcc.mp (uIoc_subset_uIcc hy)
    obtain ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ := hy <;>
      exact abs_le.mpr ⟨by linarith [le_abs_self a,neg_le_abs a],
        by linarith [le_abs_self a,neg_le_abs a]⟩
  · rw [show Y-(Y-a) = a by ring]
    ring

end GsqgSingular.FirstProfile
