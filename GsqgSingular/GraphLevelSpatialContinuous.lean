/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelBoundedStep

@[expose] public section

/-!
# Joint continuity of spatial derivatives via the two partial derivatives
-/

noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace GsqgSingular.GraphLevel.Estimates

variable {n : ℕ} {E : Set ℝ} {X : Type*} [TopologicalSpace X]

private theorem continuous_sum {F : Type*} [SeminormedAddCommGroup F]
    {u v : X → F} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x => u x + v x) := hu.add hv

set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 450000 in
theorem spatial_continuous_succ (he : UniqueDiffOn ℝ E)
    {f a b : X → Field} {p : X → Point} (hp : ∀ i, p i ∈ univ ×ˢ E)
    (ha : ∀ i, ContDiffOn ℝ n (a i) (univ ×ˢ E))
    (hb : ∀ i, ContDiffOn ℝ n (b i) (univ ×ˢ E))
    (hx : ∀ i x, ∀ y ∈ E, HasDerivAt (fun u => f i (u,y)) (a i (x,y)) x)
    (hy : ∀ i x, ∀ y ∈ E, HasDerivWithinAt (fun v => f i (x,v)) (b i (x,y)) E y)
    (hA : Continuous fun i => iteratedFDerivWithin ℝ n (a i) (univ ×ˢ E) (p i))
    (hB : Continuous fun i => iteratedFDerivWithin ℝ n (b i) (univ ×ˢ E) (p i)) :
    Continuous fun i => iteratedFDerivWithin ℝ (n+1) (f i) (univ ×ˢ E) (p i) := by
  let s : Set Point := univ ×ˢ E
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_univ.prod he
  let U := smulRightL ℝ ℝ ℝ Point ℝ (fst ℝ ℝ ℝ)
  let V := smulRightL ℝ ℝ ℝ Point ℝ (snd ℝ ℝ ℝ)
  have hd (i : X) : EqOn (fderivWithin ℝ (f i) s) (U ∘ a i + V ∘ b i) s := by
    intro z hz
    have h := hasFDerivWithinAt_prod (f := f i)
      (U := partialMap ∘ a i) (V := partialMap ∘ b i) z hz convex_univ
      (fun y h x _ => (hx i x y h).hasDerivWithinAt.hasFDerivWithinAt)
      (fun x _ y h => (hy i x y h).hasFDerivWithinAt)
      (partialMap_continuous.comp_continuousOn (ha i).continuousOn)
      (partialMap_continuous.comp_continuousOn (hb i).continuousOn)
    exact h.fderivWithin (hs z hz)
  have h₁ := (compContinuousMultilinearMapL ℝ (fun _ : Fin n => Point) ℝ _ U).continuous.comp hA
  have h₂ := (compContinuousMultilinearMapL ℝ (fun _ : Fin n => Point) ℝ _ V).continuous.comp hB
  have hsum := continuous_sum (X := X) (F := Point [×n]→L[ℝ] (Point →L[ℝ] ℝ)) h₁ h₂
  apply ((continuousMultilinearCurryRightEquiv' ℝ n Point ℝ).symm.continuous.comp hsum).congr
  intro i
  have hu := U.contDiff.comp_contDiffOn (ha i)
  have hv := V.contDiff.comp_contDiffOn (hb i)
  conv_rhs => rw [iteratedFDerivWithin_succ_eq_comp_right hs (hp i),Function.comp_apply]
  rw [iteratedFDerivWithin_congr (hd i) (hp i) n,
    iteratedFDerivWithin_add_apply (hu _ (hp i)) (hv _ (hp i)) hs (hp i),
    U.iteratedFDerivWithin_comp_left (ha i _ (hp i)) hs (hp i) le_rfl,
    V.iteratedFDerivWithin_comp_left (hb i _ (hp i)) hs (hp i) le_rfl]
  rfl

end GsqgSingular.GraphLevel.Estimates
