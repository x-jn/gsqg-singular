/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RecoveryEnergyScale

@[expose] public section

/-! # Stopping a two-phase profile at an arbitrary positive time -/

noncomputable section
open Set
namespace GsqgSingular.TrialDivision
open RecoveryEnergy (Divided)

variable {a S T t : ℝ} {E L : Path}

private theorem single (hS : 0 < S) :
    Divided 0 S (fun i => if i = 0 then 0 else S) (fun _ => S) := by
  refine ⟨by simp, by simp, ?_, ?_⟩
  · intro i hi
    obtain rfl : i = 0 := by omega
    simp
  · intro i hi
    obtain rfl : i = 0 := by omega
    simp [hS]

theorem split_at (ha : 0 ≤ a) (hS : 0 < S) :
    ∃ (N : ℕ) (τ ℓ : ℕ → ℝ), N ≤ 1 ∧ Divided N S τ ℓ ∧
      ∀ i < N+1, (τ i = 0 ∧ ℓ i ≤ a) ∨ τ i = a := by
  by_cases h : S ≤ a ∨ 0 = a
  · refine ⟨0, _, _, Nat.zero_le _, single hS, ?_⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    simpa using h
  push Not at h
  have ha' := lt_of_le_of_ne ha h.2
  let τ := fun i : ℕ => if i = 0 then 0 else if i = 1 then a else S
  let ℓ := fun i : ℕ => if i = 0 then a else S-a
  refine ⟨1, τ, ℓ, le_rfl, ⟨by simp [τ], by simp [τ], ?_, ?_⟩, ?_⟩
  · intro i hi
    interval_cases i <;> simp [τ, ℓ]
  · intro i hi
    interval_cases i <;> simp [τ, ℓ, ha, ha', h.1.le, sub_pos.mpr h.1]
  · intro i hi
    interval_cases i <;> simp [τ, ℓ]

def stitch (a : ℝ) (E L : Path) : Path := fun s => if s ≤ a then E s else L s

theorem early (h : t ≤ a) : stitch a E L t = E t := ite_eq_left h

theorem late (he : E a = L a) (h : a ≤ t) : stitch a E L t = L t := by
  rcases h.eq_or_lt with rfl | h
  · rw [early le_rfl, he]
  exact ite_eq_right (not_le.mpr h)

theorem across {P : ℝ → Field → Prop} (he : E a = L a)
    (hE : ∀ s ∈ Icc 0 a, P s (E s)) (hL : ∀ s ∈ Icc a T, P s (L s)) :
    ∀ s ∈ Icc 0 T, P s (stitch a E L s) := by
  intro s hs
  rcases le_total s a with h | h
  · rw [early h]
    exact hE s ⟨hs.1,h⟩
  rw [late he h]
  exact hL s ⟨h,hs.2⟩
/-- Closed gluing works also when the cut time varies with the trial. -/
theorem family {X : Type*} [TopologicalSpace X] {a t : X → ℝ} {x : X → Point}
    {E L : X → Path} (ha : Continuous a) (ht : Continuous t)
    (he : ∀ y, t y = a y → E y (a y) = L y (a y))
    (hE : ContinuousOn (fun y => E y (t y) (x y)) {y | t y ≤ a y})
    (hL : ContinuousOn (fun y => L y (t y) (x y)) {y | a y ≤ t y}) :
    Continuous (fun y => stitch (a y) (E y) (L y) (t y) (x y)) := by
  rw [← continuousOn_univ,
    ← show {y | t y ≤ a y} ∪ {y | a y ≤ t y} = univ from
      eq_univ_of_forall (fun y => le_total (t y) (a y))]
  refine ContinuousOn.union_of_isClosed (hE.congr ?_) (hL.congr ?_)
    (isClosed_le ht ha) (isClosed_le ha ht)
  · exact fun y hy => congrFun (early hy) _
  intro y hy
  change a y ≤ t y at hy
  rcases hy.eq_or_lt with h|h
  · exact congrFun (late (he y h.symm) h.le) _
  exact congrFun (show stitch (a y) (E y) (L y) (t y) = L y (t y) from
    ite_eq_right (not_le.mpr h)) _

end GsqgSingular.TrialDivision
