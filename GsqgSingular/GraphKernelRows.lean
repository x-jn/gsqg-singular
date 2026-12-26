/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelPartial
public import GsqgSingular.Spec
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

/-!
# Joint differentiability from continuous mixed partial derivatives

Only the first factor must be convex. In particular the second factor
can consist of the two disjoint closed intervals of vertical labels.
All derivatives are taken within their indicated sets.
-/

noncomputable section
open Set
namespace GsqgSingular.GraphKernel

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {m : ℕ} {s t : Set ℝ}

theorem joint_of_rows (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t) (hc : Convex ℝ s)
    (D : ℕ → ℕ → Point → F)
    (hD : ∀ i j, i+j ≤ m → ContinuousOn (D i j) (s ×ˢ t))
    (hx : ∀ i j, i+j < m → ∀ x ∈ s, ∀ y ∈ t,
      HasDerivWithinAt (fun u => D i j (u,y)) (D (i+1) j (x,y)) s x)
    (hy : ∀ i j, i+j < m → ∀ x ∈ s, ∀ y ∈ t,
      HasDerivWithinAt (fun u => D i j (x,u)) (D i (j+1) (x,y)) t y) :
    ContDiffOn ℝ m (D 0 0) (s ×ˢ t) := by
  have hd (n i j : ℕ) (hn : i+j+n ≤ m) : ContDiffOn ℝ n (D i j) (s ×ˢ t) := by
    induction n generalizing i j with
    | zero =>
      rw [Nat.cast_zero,contDiffOn_zero]
      exact hD i j hn
    | succ n ih =>
      have hl : i+j < m := by omega
      let U := fun p => ContinuousLinearMap.toSpanSingleton ℝ (D (i+1) j p)
      let V := fun p => ContinuousLinearMap.toSpanSingleton ℝ (D i (j+1) p)
      have hu : ContDiffOn ℝ n U (s ×ˢ t) :=
        (contDiffOn_const (c := ContinuousLinearMap.id ℝ ℝ)).smulRight
          (ih (i+1) j (by omega))
      have hv : ContDiffOn ℝ n V (s ×ˢ t) :=
        (contDiffOn_const (c := ContinuousLinearMap.id ℝ ℝ)).smulRight
          (ih i (j+1) (by omega))
      have hL : ContDiffOn ℝ n (fun p => (U p).coprod (V p)) (s ×ˢ t) :=
        (hu.clm_comp (contDiffOn_const (c := ContinuousLinearMap.fst ℝ ℝ ℝ))).add
          (hv.clm_comp (contDiffOn_const (c := ContinuousLinearMap.snd ℝ ℝ ℝ)))
      rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (hs.prod ht)]
      refine ⟨by simp, _, hL, fun p hp => ?_⟩
      exact GraphLevel.hasFDerivWithinAt_prod p hp hc
        (fun y hy' x hx' => (hx i j hl x hx' y hy').hasFDerivWithinAt)
        (fun x hx' y hy' => (hy i j hl x hx' y hy').hasFDerivWithinAt)
        hu.continuousOn hv.continuousOn
  exact hd m 0 0 (by simp)

end GsqgSingular.GraphKernel
