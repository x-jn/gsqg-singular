/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.ClassicalTraceSpec
public import GsqgSingular.GraphLevelPartial

@[expose] public section

/-! # Joint continuous differentiability on the entire closed time slab -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace GsqgSingular.ClosedTrace

variable {S : ℝ} {F : Path} {u : Velocity}

theorem ContinuousSlices.joint {E : Type*} [NormedAddCommGroup E]
    {V : ℝ → Point → E} (h : ContinuousSlices S V)
    (hV : ∀ t ∈ Icc 0 S, Continuous (V t)) :
    ContinuousOn V.uncurry (Icc 0 S ×ˢ (univ : Set Point)) := by
  rintro ⟨t,x⟩ ⟨ht,_⟩
  apply Metric.continuousWithinAt_iff.mpr
  intro ε he
  obtain ⟨δ,hδ,hv⟩ := Metric.continuousWithinAt_iff.mp
    ((hV _ ht).continuousWithinAt (s := univ) (x := x)) _ (half_pos he)
  have h' := Metric.tendstoUniformly_iff.mp (h t ht) _ (half_pos he)
  obtain ⟨r,hr,hw⟩ := Metric.mem_nhdsWithin_iff.mp h'
  refine ⟨min r δ,lt_min hr hδ,?_⟩
  rintro ⟨s,y⟩ ⟨hs,_⟩ hd
  rw [Prod.dist_eq,lt_min_iff,max_lt_iff,max_lt_iff] at hd
  exact (dist_triangle _ (V t y) _).trans_lt
    ((add_lt_add ((dist_comm _ _).trans_lt (hw ⟨mem_ball.mpr hd.1.1,hs⟩ y)) (hv trivial hd.2.2)).trans_eq (add_halves ε))

open ContinuousLinearMap in
theorem joint_C1 (hS : 0 < S) (h : ∀ t ∈ Icc 0 S, ContDiff ℝ 1 (F t))
    (hd : ContinuousSlices S (fun t => fderiv ℝ (F t)))
    (hv : ContinuousOn u.uncurry (Icc 0 S ×ˢ (univ : Set Point)))
    (ht : ∀ t ∈ Icc 0 S, ∀ x,
      HasDerivWithinAt (fun r => F r x) (-(fderiv ℝ (F t) x (u t x))) (Icc 0 S) t) :
    ContDiffOn ℝ 1 F.uncurry (Icc 0 S ×ˢ (univ : Set Point)) := by
  let C := Icc 0 S ×ˢ (univ : Set Point)
  let V := fun p : ℝ × Point => fderiv ℝ (F p.1) p.2
  let U := fun p => (1 : ℝ →L[ℝ] ℝ).smulRight (-V p (u.uncurry p))
  have hc : ContinuousOn V C := hd.joint (fun t h' => (h t h').continuous_fderiv one_ne_zero)
  have hu : ContinuousOn U C :=
    (smulRightL ℝ ℝ ℝ ℝ ℝ 1).continuous.comp_continuousOn (hc.clm_apply hv).neg
  have hL : ContinuousOn (fun p => (U p).coprod (V p)) C :=
    (hu.clm_comp (continuousOn_const (c := fst ℝ ℝ Point))).add
      (hc.clm_comp (continuousOn_const (c := snd ℝ ℝ Point)))
  have hC : UniqueDiffOn ℝ C := (uniqueDiffOn_Icc hS).prod uniqueDiffOn_univ
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hC]
  refine ⟨by simp,_,contDiffOn_zero.mpr hL,fun p hp => ?_⟩
  exact GraphLevel.hasFDerivWithinAt_prod (f := F.uncurry) (U := U) (V := V)
    p hp (convex_Icc _ _) (fun x _ t ht' => (ht t ht' x).hasFDerivWithinAt)
    (fun t ht' x _ =>
      ((h t ht').differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt) hu hc

end GsqgSingular.ClosedTrace
