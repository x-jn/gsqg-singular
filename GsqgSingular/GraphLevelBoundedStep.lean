/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelBounds
public import GsqgSingular.GraphLevelJoint
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Normed.Operator.Prod

@[expose] public section

/-!
# Quantitative product differentiation on the label domain
-/

noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace GsqgSingular.GraphLevel.Estimates

variable {n : ℕ} {s : Set Point} {f a b : Field} {C B : ℝ}

/-- Enlarge a common bound for a function and its Fréchet derivatives. -/
theorem Bounded.enlarge (hf : Bounded s n C f) (h : C ≤ B) : Bounded s n B f :=
  ⟨hf.reg,fun k hk x hx => (hf.bound k hk x hx).trans h⟩

theorem Bounded.congr (hf : Bounded s n C f) (h : EqOn a f s) : Bounded s n C a := by
  refine ⟨hf.reg.congr h,fun k hk z hz => ?_⟩
  rw [iteratedFDerivWithin_congr h hz]
  exact hf.bound k hk z hz

theorem Bounded.truncate {k : ℕ} (hf : Bounded s n C f) (h : k ≤ n) :
    Bounded s k C f :=
  ⟨hf.reg.of_le (by exact_mod_cast h),fun _ hj => hf.bound _ (hj.trans h)⟩

private theorem bounded_direction (hs : UniqueDiffOn ℝ s)
    (ha : Bounded s n C a) {L : Point →L[ℝ] ℝ} (hL : ‖L‖ ≤ 1) :
    Bounded s n C (fun z => L.smulRight (a z)) := by
  let M : ℝ →L[ℝ] Point →L[ℝ] ℝ := smulRightL ℝ ℝ ℝ Point ℝ L
  have hm : ‖M‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => by
    change ‖L.smulRight r‖ ≤ 1 * ‖r‖
    rw [L.norm_smulRight_apply]
    exact mul_le_mul_of_nonneg_right hL (norm_nonneg _)
  change Bounded s n C (M ∘ a)
  refine ⟨M.contDiff.comp_contDiffOn ha.reg,fun k hk z hz => ?_⟩
  have h := M.norm_iteratedFDerivWithin_comp_left (ha.reg z hz) hs hz
    (show (k : ℕ∞ω) ≤ n by exact_mod_cast hk)
  exact h.trans ((mul_le_of_le_one_left (norm_nonneg _) hm).trans (ha.bound k hk z hz))

set_option maxHeartbeats 700000 in
theorem bounded_step {E : Set ℝ} (he : UniqueDiffOn ℝ E)
    (hf : ∀ z ∈ (univ : Set ℝ) ×ˢ E, ‖f z‖ ≤ C+C)
    (ha : Bounded (univ ×ˢ E) n C a) (hb : Bounded (univ ×ˢ E) n C b)
    (hx : ∀ x, ∀ y ∈ E, HasDerivAt (fun u => f (u,y)) (a (x,y)) x)
    (hy : ∀ x, ∀ y ∈ E, HasDerivWithinAt (fun v => f (x,v)) (b (x,y)) E y) :
    Bounded (univ ×ˢ E) (n+1) (C+C) f := by
  let S : Set Point := univ ×ˢ E
  have hs : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod he
  let A := fun z => (fst ℝ ℝ ℝ).smulRight (a z)
  let B := fun z => (snd ℝ ℝ ℝ).smulRight (b z)
  have hA : Bounded S n C A := bounded_direction hs ha (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ)
  have hB : Bounded S n C B := bounded_direction hs hb (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ)
  have hd (z : Point) (hz : z ∈ S) : HasFDerivWithinAt f ((A+B) z) S z := by
    have h₁ := partialMap_continuous.comp_continuousOn ha.reg.continuousOn
    have h₂ := partialMap_continuous.comp_continuousOn hb.reg.continuousOn
    exact hasFDerivWithinAt_prod (U := partialMap ∘ a) (V := partialMap ∘ b)
      z hz convex_univ
      (fun y h x _ => (hx x y h).hasDerivWithinAt.hasFDerivWithinAt)
      (fun x _ y h => (hy x y h).hasFDerivWithinAt) h₁ h₂
  refine ⟨?_,?_⟩
  · rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hs]
    exact ⟨by simp,A+B,hA.reg.add hB.reg,hd⟩
  rintro (_|k) hk z hz
  · rw [norm_iteratedFDerivWithin_zero]
    exact hf z hz
  have hl := Nat.le_of_succ_le_succ hk
  have hu : EqOn (fderivWithin ℝ f S) (A+B) S := fun x h => (hd x h).fderivWithin (hs x h)
  have h₁ := hA.reg.of_le (by exact_mod_cast hl : (k : ℕ∞ω) ≤ n)
  have h₂ := hB.reg.of_le (by exact_mod_cast hl : (k : ℕ∞ω) ≤ n)
  rw [iteratedFDerivWithin_succ_eq_comp_right hs hz,Function.comp_apply,
    LinearIsometryEquiv.norm_map,iteratedFDerivWithin_congr hu hz k,
    iteratedFDerivWithin_add_apply (h₁ z hz) (h₂ z hz) hs hz]
  exact (norm_add_le _ _).trans (add_le_add (hA.bound k hl z hz) (hB.bound k hl z hz))

end GsqgSingular.GraphLevel.Estimates
