/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationTracked
public import GsqgSingular.LateGraphPrimitive
public import GsqgSingular.PropagatorZeroSource

@[expose] public section

/-!
# Zero extension of the selected velocity and the primitive at frequency zero

A comparison of clamped paths on a common interval gives L¹ control
of their zero extensions. After integration the latter control is
uniform, including across the moving starting time.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
open scoped Real ENNReal Topology
namespace GsqgSingular.LateIteration
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

open MeasureTheory Propagator
open WeightedStep (extend extend_on)

variable {X : Type*} [TopologicalSpace X] {a : ℝ} {P : Moving} {Q : X → Moving}
  {F : Type*} [NormedAddCommGroup F]

theorem clamped (v : C(P.Time,F)) :
    v.comp (clamp (Icc a 0) P) = align a v := by
  refine ContinuousMap.ext fun t => ?_
  have ht : max P.a t.val ∈ Icc P.a 0 :=
    ⟨le_max_left _ _,max_le P.interval t.property.2⟩
  change v (projIcc P.a 0 P.interval t) = extend v (max P.a t.val)
  rw [extend_on _ ht]
  exact congrArg v (Subtype.ext (by rw [coe_projIcc,min_eq_right t.property.2]))

theorem align_gap (v : C(P.Time,F))
    {R : Moving} (h' : a ≤ R.a) (w : C(R.Time,F)) :
    ‖align R.a v - w‖ ≤ ‖v.comp (clamp (Icc a 0) P) - w.comp (clamp (Icc a 0) R)‖ := by
  rw [clamped,clamped]
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t => ?_
  have ht : t.val ∈ Icc a 0 := ⟨h'.trans t.property.1,t.property.2⟩
  have hh := (align a v - align a w).norm_coe_le_norm ⟨t.val,ht⟩
  change ‖extend v (max P.a t.val) - extend w (max R.a t.val)‖ ≤ _ at hh
  rw [max_eq_right t.property.1,extend_on _ t.property] at hh
  exact hh

theorem zero_limit {v : ∀ x, C((Q x).Time,F)}
    (ha : ∀ x, a ≤ (Q x).a) (hs : Continuous fun x => (Q x).a)
    (hv : Continuous fun x => (v x).comp (clamp (Icc a 0) (Q x))) (x : X) :
    Tendsto (fun y => ∫ t in a..0, ‖extend (v x) t - extend (v y) t‖) (𝓝 x) (𝓝 0) := by
  refine zeroExtend_tendsto (N := v x) (u' := fun y => (Q y).a) (N' := v)
    ((ha x).trans (Q x).interval) (hs.tendsto x) ?_
  have hh := tendsto_iff_norm_sub_tendsto_zero.mp (hv.tendsto x)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_) hh
  exact (align_gap (v x) (ha y) (v y)).trans_eq (norm_sub_rev _ _)

variable [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
theorem zero_integral_before (v : C(P.Time,F)) {b : ℝ} (ha : a ≤ b) (hb : b ≤ P.a) :
    ∫ t in a..b, extend v t = 0 := by
  calc
    _ = ∫ _t in a..b, (0:F) := by
      refine intervalIntegral.integral_congr_Ioo_of_le ha fun t ht => ?_
      exact dite_eq_right fun h => (ht.2.trans_le hb).not_ge h.1
    _ = 0 := by simp

theorem integral_clamp (v : C(P.Time,F)) (ha : a ≤ P.a) (t : Icc a 0) :
    (P.integralPath v).comp (clamp (Icc a 0) P) t = ∫ s in a..t.val, extend v s := by
  change P.integralPath v (projIcc P.a 0 P.interval t.val) = _
  rcases le_total t.val P.a with ht|ht
  · rw [projIcc_of_le_left _ ht,zero_integral_before v t.property.1 ht]
    exact P.integralPath_left v
  rw [projIcc_of_mem _ (show t.val ∈ Icc P.a 0 from ⟨ht,t.property.2⟩)]
  have h := zeroExtend_integrable v
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable : IntervalIntegrable (extend v) volume a P.a)
    (h.intervalIntegrable : IntervalIntegrable (extend v) volume P.a t.val),
    zero_integral_before v ha le_rfl,zero_add]
  rfl

theorem integral_change {R : Moving} (v : C(P.Time,F)) (w : C(R.Time,F))
    (hv : a ≤ P.a) (hw : a ≤ R.a) :
    ‖(P.integralPath v).comp (clamp (Icc a 0) P) -
      (R.integralPath w).comp (clamp (Icc a 0) R)‖ ≤
      ∫ t in a..0, ‖extend v t - extend w t‖ := by
  have hi := zeroExtend_integrable v
  have hj := zeroExtend_integrable w
  refine (ContinuousMap.norm_le _ (intervalIntegral.integral_nonneg
    (hv.trans P.interval) (fun _ _ => norm_nonneg _))).mpr fun t => ?_
  rw [sub_apply,integral_clamp _ hv,integral_clamp _ hw,
    ← intervalIntegral.integral_sub hi.intervalIntegrable hj.intervalIntegrable]
  exact (intervalIntegral.norm_integral_le_integral_norm t.property.1).trans
    (intervalIntegral.integral_mono_interval le_rfl t.property.1 t.property.2
      (.of_forall fun _ => norm_nonneg _) ((hi.sub hj).norm.intervalIntegrable))

theorem integral_continuous {v : ∀ x, C((Q x).Time,F)}
    (ha : ∀ x, a ≤ (Q x).a) (hs : Continuous fun x => (Q x).a)
    (hv : Continuous fun x => (v x).comp (clamp (Icc a 0) (Q x))) :
    Continuous fun x => ((Q x).integralPath (v x)).comp (clamp (Icc a 0) (Q x)) := by
  refine continuous_iff_continuousAt.mpr fun x =>
    tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_) (zero_limit ha hs hv x)
  rw [norm_sub_rev]
  exact integral_change _ _ (ha x) (ha y)

end GsqgSingular.LateIteration
