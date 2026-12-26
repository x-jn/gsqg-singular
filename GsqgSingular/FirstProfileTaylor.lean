/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileDifference

@[expose] public section

/-!
# Uniform and quadratic bounds in a physical column

The functions u and v denote displacements. Their values away from
the support of p are unrestricted. The estimates apply to the whole
vertical line including the ends of the bands.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set MeasureTheory GraphLevel

def column (p u : ℝ → ℝ) (Y : ℝ) : ℝ := profile p (fun y => y + u y) Y

variable {p u v : ℝ → ℝ} {Y B D K η : ℝ}

theorem column_small (hp : Integrable p) (hB : 0 ≤ B) (hη : 0 ≤ η)
    (hb : ∀ y, |p y| ≤ B) (hu : ∀ y, p y ≠ 0 → |u y| ≤ η)
    (hi : Integrable ({y | Y < y + u y}.indicator p)) :
    |column p u Y - profile p id Y| ≤ 2*B*η := by
  refine comparison (a := Y) hi (hp.indicator measurableSet_Ioi) hη hB ?_
  intro y hy hm
  have h := mismatch (x := y) (y := y + u y) (Y := Y) (fun h => hm h.symm)
  exact ⟨h.trans (by simpa using hu y hy),hb y⟩

theorem column_compare (hB : 0 ≤ B) (hη : 0 ≤ η) (hb : ∀ y, |p y| ≤ B)
    (hu : ∀ y z, p y ≠ 0 → p z ≠ 0 → |u y - u z| ≤ 1/2 * |y-z|)
    (hd : ∀ y, p y ≠ 0 → |u y - v y| ≤ η)
    (hi : Integrable ({y | Y < y + u y}.indicator p))
    (hj : Integrable ({y | Y < y + v y}.indicator p)) :
    |column p u Y - column p v Y| ≤ 8*B*η := by
  have hmis y (hy : p y ≠ 0) (hm : ¬ (Y < y+u y ↔ Y < y+v y)) :
      |y+u y-Y| ≤ η := by
    have h := mismatch hm
    rw [add_sub_add_left_eq_sub] at h
    exact h.trans (hd y hy)
  have hcenter : ∃ a, ∀ y, p y ≠ 0 → ¬ (Y < y+u y ↔ Y < y+v y) →
      |y-a| ≤ 4*η ∧ |p y| ≤ B := by
    by_cases h : ∃ z, p z ≠ 0 ∧ ¬ (Y < z+u z ↔ Y < z+v z)
    · obtain ⟨z,hz,hm⟩ := h
      refine ⟨z,?_⟩
      intro y hy hn
      have h₁ := abs_le.mp (hmis z hz hm)
      have h₂ := abs_le.mp (hmis y hy hn)
      have h₃ := abs_le.mp (hu y z hy hz)
      refine ⟨?_,hb y⟩
      rcases le_total y z with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr h)] at h₃ ⊢
        linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr h)] at h₃ ⊢
        linarith
    · exact ⟨0,fun y hy hm => (h ⟨y,hy,hm⟩).elim⟩
  obtain ⟨a,ha⟩ := hcenter
  exact (comparison hi hj (by positivity) hB ha).trans_eq (by ring)

theorem column_taylor (hp : Integrable p) (hB : 0 ≤ B) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hη : 0 ≤ η) (hb : ∀ y, |p y| ≤ B)
    (hd : ∀ y, |p y - p Y| ≤ D*|y-Y|)
    (hu : ∀ y, p y ≠ 0 → |u y| ≤ η)
    (hl : ∀ y, p y ≠ 0 → p Y ≠ 0 → |u y-u Y| ≤ K*|y-Y|)
    (hi : Integrable ({y | Y < y + u y}.indicator p)) :
    |column p u Y - profile p id Y - p Y * u Y| ≤ 2*B*K*η + 2*D*η^2 := by
  by_cases hy : p Y = 0
  · rw [hy,zero_mul,sub_zero]
    have h := comparison (a := Y) (R := η) (B := D*η) (g := fun y => y + u y)
      (h := id) hi (hp.indicator measurableSet_Ioi) hη (by positivity)
    refine (h ?_).trans ?_
    · intro y h₁ h₂
      have hw : |y-Y| ≤ η :=
        (mismatch (x := y) (y := y + u y) (Y := Y) (fun h => h₂ h.symm)).trans
          (by simpa using hu y h₁)
      refine ⟨hw,?_⟩
      simpa only [hy,sub_zero] using (hd y).trans (mul_le_mul_of_nonneg_left hw hD)
    · linarith only [show 0 ≤ 2*B*K*η by positivity]
  have h₁ : |column p u Y - profile p (fun y => y + u Y) Y| ≤ 2*B*(K*η) := by
    refine comparison (a := Y-u Y) hi (translated_integrable hp _ _) (by positivity) hB ?_
    intro y h hm
    have hw : |y-Y| ≤ η := by
      obtain ⟨h₁,h₂⟩ := abs_le.mp (hu y h)
      obtain ⟨h₃,h₄⟩ := abs_le.mp (hu Y hy)
      by_contra hn
      apply hm
      rcases lt_or_gt_of_ne (show y ≠ Y by rintro rfl; simp [hη] at hn) with hlt | hgt
      · rw [abs_of_neg (sub_neg.mpr hlt)] at hn
        exact iff_of_false (by linarith) (by linarith)
      · rw [abs_of_pos (sub_pos.mpr hgt)] at hn
        exact iff_of_true (by linarith) (by linarith)
    have hxy := mismatch (x := y+u Y) (y := y+u y) (Y := Y) (fun h => hm h.symm)
    rw [add_sub_add_left_eq_sub,abs_sub_comm (u Y),show y+u Y-Y = y-(Y-u Y) by ring] at hxy
    exact ⟨hxy.trans ((hl y h hy).trans (mul_le_mul_of_nonneg_left hw hK)),hb y⟩
  have h₂ := (translation_remainder hp hD hd (u Y)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hu Y hy) 2) hD)
  have h₃ : 0 ≤ D*η^2 := by positivity
  apply abs_le.mpr
  constructor <;> linarith only [h₃,(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2]

end GsqgSingular.FirstProfile
