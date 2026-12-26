/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelPartial
public import GsqgSingular.GraphLevel

@[expose] public section

/-!
# Time and space derivatives on the closed sheets
-/

noncomputable section
open Set ContinuousLinearMap

namespace GsqgSingular.GraphLevel

def partialMap (a : ℝ) : ℝ →L[ℝ] ℝ := (1 : ℝ →L[ℝ] ℝ).smulRight a

theorem partialMap_continuous : Continuous partialMap :=
  (smulRightL ℝ ℝ ℝ ℝ ℝ 1).continuous

/-- The label set need not be convex. Both time endpoints are included. -/
theorem contDiffOn_event_succ {n : ℕ} {I J : Set ℝ} {Z A B C : Event → ℝ} (hi : UniqueDiffOn ℝ I)
    (hc : Convex ℝ I) (hj : UniqueDiffOn ℝ J)
    (hA : ContDiffOn ℝ n A (shape I J)) (hB : ContDiffOn ℝ n B (shape I J))
    (hC : ContDiffOn ℝ n C (shape I J))
    (ht : ∀ t ∈ I, ∀ x, ∀ y ∈ J,
      HasDerivWithinAt (fun s => Z ((s,x),y)) (A ((t,x),y)) I t)
    (hx : ∀ t ∈ I, ∀ x, ∀ y ∈ J,
      HasDerivAt (fun u => Z ((t,u),y)) (B ((t,x),y)) x)
    (hy : ∀ t ∈ I, ∀ x, ∀ y ∈ J,
      HasDerivWithinAt (fun v => Z ((t,x),v)) (C ((t,x),y)) J y) :
    ContDiffOn ℝ (n+1) Z (shape I J) := by
  let U := fun p => (partialMap (A p)).coprod (partialMap (B p))
  let V := fun p => partialMap (C p)
  have ha : ContDiffOn ℝ n (fun p => partialMap (A p)) (shape I J) :=
    (contDiffOn_const (c := (1 : ℝ →L[ℝ] ℝ))).smulRight hA
  have hb : ContDiffOn ℝ n (fun p => partialMap (B p)) (shape I J) :=
    (contDiffOn_const (c := (1 : ℝ →L[ℝ] ℝ))).smulRight hB
  have hU : ContDiffOn ℝ n U (shape I J) :=
    (ha.clm_comp (contDiffOn_const (c := fst ℝ ℝ ℝ))).add
      (hb.clm_comp (contDiffOn_const (c := snd ℝ ℝ ℝ)))
  have hV : ContDiffOn ℝ n V (shape I J) :=
    (contDiffOn_const (c := (1 : ℝ →L[ℝ] ℝ))).smulRight hC
  have hL : ContDiffOn ℝ n (fun p => (U p).coprod (V p)) (shape I J) :=
    (hU.clm_comp (contDiffOn_const (c := fst ℝ Point ℝ))).add
      (hV.clm_comp (contDiffOn_const (c := snd ℝ Point ℝ)))
  rw [contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (unique_shape hi hj)]
  refine ⟨by simp,_,hL,fun p hp => ?_⟩
  refine hasFDerivWithinAt_prod p hp (hc.prod convex_univ) ?_ ?_ hU.continuousOn hV.continuousOn
  · intro y hy' p hp
    have hι : MapsTo (fun q => (q,y)) (I ×ˢ (univ : Set ℝ)) (shape I J) :=
      fun _ h => ⟨h,hy'⟩
    have hι' : ContinuousOn (fun q : Point => (q,y)) (I ×ˢ univ) :=
      continuousOn_id.prodMk continuousOn_const
    exact hasFDerivWithinAt_prod (f := fun q => Z (q,y))
      (U := fun q => partialMap (A (q,y))) (V := fun q => partialMap (B (q,y))) p hp hc
      (fun x _ t ht' => (ht t ht' x y hy').hasFDerivWithinAt)
      (fun t ht' x _ => (hx t ht' x y hy').hasDerivWithinAt.hasFDerivWithinAt)
      (ha.continuousOn.comp hι' hι) (hb.continuousOn.comp hι' hι)
  · intro p hp y hy'
    exact (hy p.1 hp.1 p.2 y hy').hasFDerivWithinAt

theorem contDiffOn_event {I J : Set ℝ} {Z A B C : Event → ℝ} (hi : UniqueDiffOn ℝ I)
    (hc : Convex ℝ I) (hj : UniqueDiffOn ℝ J)
    (hA : ContinuousOn A (shape I J)) (hB : ContinuousOn B (shape I J))
    (hC : ContinuousOn C (shape I J))
    (ht : ∀ t ∈ I, ∀ x, ∀ y ∈ J,
      HasDerivWithinAt (fun s => Z ((s,x),y)) (A ((t,x),y)) I t)
    (hx : ∀ t ∈ I, ∀ x, ∀ y ∈ J,
      HasDerivAt (fun u => Z ((t,u),y)) (B ((t,x),y)) x)
    (hy : ∀ t ∈ I, ∀ x, ∀ y ∈ J,
      HasDerivWithinAt (fun v => Z ((t,x),v)) (C ((t,x),y)) J y) :
    ContDiffOn ℝ 1 Z (shape I J) := by
  simpa only [Nat.cast_zero,zero_add] using
    (contDiffOn_event_succ (n := 0) (A := A) (B := B) (C := C) (Z := Z) hi hc hj
      (by simpa only [Nat.cast_zero,contDiffOn_zero] using hA)
      (by simpa only [Nat.cast_zero,contDiffOn_zero] using hB)
      (by simpa only [Nat.cast_zero,contDiffOn_zero] using hC) ht hx hy)

end GsqgSingular.GraphLevel
