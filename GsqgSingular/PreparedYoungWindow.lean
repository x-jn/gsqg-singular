/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PeriodicYoungCut
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section

/-!
# The fixed smooth window for the physical comparison
-/

noncomputable section
open Set Real
open scoped ContDiff

namespace GsqgSingular.PreparedYoung
open PeriodicYoung (ramp ramp_one ramp_zero ramp_smooth)

def ζ (y : ℝ) : ℝ :=
  ramp ((3/5)^2) ((7/10)^2) (y^2) * ramp (-(7/5)^2) (-(13/10)^2) (-y^2)

theorem ζ_smooth : ContDiff ℝ ∞ ζ :=
  ((ramp_smooth _ _).comp (contDiff_id.pow 2)).mul
    ((ramp_smooth _ _).comp (contDiff_id.pow 2).neg)

theorem ζ_even (y : ℝ) : ζ (-y) = ζ y := by simp [ζ]

theorem ζ_range (y : ℝ) : ζ y ∈ Icc (0:ℝ) 1 := by
  have ht (a b t : ℝ) : ramp a b t ∈ Icc (0:ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  exact ⟨mul_nonneg (ht _ _ _).1 (ht _ _ _).1,
    (mul_le_of_le_one_left (ht _ _ _).1 (ht _ _ _).2).trans (ht _ _ _).2⟩

theorem ζ_one {y : ℝ} (hy : 7/10 ≤ |y|) (hy' : |y| ≤ 13/10) : ζ y = 1 := by
  have h := pow_le_pow_left₀ (by norm_num) hy 2
  have h' := pow_le_pow_left₀ (abs_nonneg _) hy' 2
  rw [sq_abs] at h h'
  rw [ζ,ramp_one (by norm_num) h,ramp_one (by norm_num) (neg_le_neg h'),one_mul]

theorem ζ_zero {y : ℝ} (hy : |y| ≤ 3/5 ∨ 7/5 ≤ |y|) : ζ y = 0 := by
  rcases hy with hy|hy
  · have h := pow_le_pow_left₀ (abs_nonneg _) hy 2
    rw [sq_abs] at h
    rw [ζ,ramp_zero (by norm_num) h,zero_mul]
  · have h := pow_le_pow_left₀ (by norm_num) hy 2
    rw [sq_abs] at h
    rw [ζ,ramp_zero (by norm_num) (neg_le_neg h),mul_zero]

theorem ζ_compact : HasCompactSupport ζ :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=-(7/5:ℝ)) (b:=7/5))
    (fun _ h => abs_le.mp (le_of_not_gt fun hn => h (ζ_zero (Or.inr hn.le))))

theorem ζ_bounds (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ n, ∀ y, ‖iteratedFDeriv ℝ i ζ y‖ ≤ C :=
  ζ_compact.exists_bound_iteratedFDeriv ζ_smooth n

def window (z : Point) := ζ z.2

theorem window_smooth : ContDiff ℝ ∞ window := ζ_smooth.comp contDiff_snd

def windowCost (n : ℕ) := (ζ_bounds n).choose

theorem windowCost_nonneg (n : ℕ) : 0 ≤ windowCost n := (ζ_bounds n).choose_spec.1

theorem window_bound (n : ℕ) (z : Point) : ‖iteratedFDeriv ℝ n window z‖ ≤ windowCost n := by
  let P := ContinuousLinearMap.snd ℝ ℝ ℝ
  change ‖iteratedFDeriv ℝ n (ζ ∘ P) z‖ ≤ _
  rw [P.iteratedFDeriv_comp_right (n:=∞) ζ_smooth z (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans
    ((ζ_bounds n).choose_spec.2 n le_rfl (P z))
  have hp : ‖P‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ..
  simpa using (show ‖P‖ ^ n ≤ 1 from pow_le_one₀ (norm_nonneg P) hp)

end GsqgSingular.PreparedYoung
