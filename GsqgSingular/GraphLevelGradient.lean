/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelKinematics

@[expose] public section

/-!
# Spatial bounds for the scalar

Horizontal differentiability of the untruncated potential will use bounded
gradients of W, not decay in the horizontal coordinate.
-/

noncomputable section

namespace GsqgSingular.GraphLevel

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff

variable {e t : ℝ} {p lam : ℝ → ℝ} {I : Set ℝ} {Z : Event → ℝ}

/-- Bound on the unscaled horizontal slope at the specified time. -/
def HorizontalBound (I : Set ℝ) (e : ℝ) (Z : Event → ℝ) (t M : ℝ) : Prop :=
  ∀ x, ∀ y ∈ bands e, ‖fderivWithin ℝ Z (shape I (bands e)) ((t,x),y) ((0,1),0)‖ ≤ M

namespace Admissible

variable (A : Admissible e I p Z)
include A

theorem bounded_density : ∃ P : ℝ, 0 ≤ P ∧ ∀ y ∈ bands e, |p y| ≤ P := by
  have hc : IsCompact (bands e) := isCompact_Icc.union isCompact_Icc
  obtain ⟨P,hP⟩ := hc.exists_bound_of_continuousOn A.density.continuousOn
  exact ⟨max P 0, le_max_right _ _, fun y hy =>
    (show |p y| ≤ P from hP y hy).trans (le_max_left _ _)⟩

/-- The physical profile has compact vertical support, including its first
spatial derivative. No time derivative bounds occur in this assertion. -/
theorem gradient_vanishes (hi : UniqueDiffOn ℝ I) (hl : ContDiffOn ℝ 1 lam I)
    (ht : t ∈ I) {z : Point} (hz : ¬(3/4 < |z.2| ∧ |z.2| < 5/4)) :
    fderiv ℝ (slice (W p lam Z) t) z = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  have hd := slice_derivative (A.W_C1 hi hl) ht z v
  rw [A.outside hi hl ht hz] at hd
  exact hd

/-- Bound the spatial differential in the max norm used for Point. -/
theorem gradient_bound (hi : UniqueDiffOn ℝ I) (hl : ContDiffOn ℝ 1 lam I)
    (ht : t ∈ I) {P M : ℝ} (hp : 0 ≤ P) (hP : ∀ y ∈ bands e, |p y| ≤ P)
    (hm : 0 ≤ M) (hM : HorizontalBound I e Z t M) (z : Point) :
    ‖fderiv ℝ (slice (W p lam Z) t) z‖ ≤ (1 + |lam t| * M) * (2 * P) := by
  obtain ⟨X,Y⟩ := z
  have hW := A.W_C1 hi hl
  have hC : 0 ≤ (1 + |lam t| * M) * (2 * P) := by positivity
  by_cases h : ∃ y ∈ bands e, Y = y + Z ((t,lam t * X),y)
  case neg =>
    push Not at h
    have hzero : fderiv ℝ (slice (W p lam Z) t) (X,Y) = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      have hd := slice_derivative hW ht (X,Y) v
      rw [A.off_sheet hi hl ht h] at hd
      exact hd
    rwa [hzero,norm_zero]
  obtain ⟨y,hy,rfl⟩ := h
  let F := fderivWithin ℝ Z (shape I (bands e)) ((t,lam t * X),y)
  let Y := y + Z ((t,lam t * X),y)
  let D := fderivWithin ℝ (W p lam Z) (cylinder I) ((t,X),Y)
  have hd := A.differential_on_graph hi hl ht hy
    (hl.differentiableOn one_ne_zero _ ht).hasDerivWithinAt X
  have he (v w : ℝ) : D ((0,v),w) = v * D ((0,1),0) + w * D ((0,0),1) := by
    rw [show (((0,v),w) : Event) =
        v • (((0,1),0) : Event) + w • (((0,0),1) : Event) by simp,
      map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have hyD : (1 + F ((0,0),1)) * D ((0,0),1) = -p y := by
    have h := hd 0 0 1
    simp only [mul_zero,add_zero,mul_one] at h
    change D ((0,0),1 + F ((0,0),1)) = -p y at h
    rwa [he,zero_mul,zero_add] at h
  have hxD : D ((0,1),0) = -(lam t * F ((0,1),0)) * D ((0,0),1) := by
    have h := hd 0 1 0
    simp only [mul_zero,add_zero,zero_add,mul_one] at h
    change D ((0,1),F ((0,lam t),0)) = 0 at h
    rw [he,one_mul,show (((0,lam t),0) : Event) = lam t • (((0,1),0) : Event) by simp,
      map_smul,smul_eq_mul] at h
    linarith
  have hFy : |F ((0,0),1)| ≤ 1/16 := A.slope _ ⟨⟨ht,trivial⟩,hy⟩
  have hFx : |F ((0,1),0)| ≤ M := hM _ _ hy
  have hb : |D ((0,0),1)| ≤ 2 * P := by
    have hpos : 1/2 ≤ |1 + F ((0,0),1)| := by
      linarith [le_abs_self (1 + F ((0,0),1)),(abs_le.mp hFy).1]
    have hn := congrArg abs hyD
    rw [abs_mul,abs_neg] at hn
    linarith [mul_le_mul_of_nonneg_right hpos (abs_nonneg (D ((0,0),1))),hP _ hy]
  have hx : |D ((0,1),0)| ≤ |lam t| * M * (2 * P) := by
    rw [hxD,abs_mul,abs_neg,abs_mul]
    gcongr
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro v
  rw [slice_derivative hW ht]
  change |D ((0,v.1),v.2)| ≤ _
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have h₁ : |v.1| ≤ ‖v‖ := norm_fst_le v
  have h₂ : |v.2| ≤ ‖v‖ := norm_snd_le v
  calc
    _ ≤ ‖v‖ * (|lam t| * M * (2 * P)) + ‖v‖ * (2 * P) := by gcongr
    _ = _ := by ring

end Admissible
end GsqgSingular.GraphLevel
