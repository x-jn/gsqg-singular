/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphObserve
public import GsqgSingular.LateGraphBounds
public import GsqgSingular.WeightedStepMoving

@[expose] public section

/-!
# Supplying the least source controls to the signed response family
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 760000
open Set MeasureTheory Real
open scoped ENNReal
namespace GsqgSingular.LateGraph.Motion
open Horizontal VerticalJet Capped Propagator Hyperplane
open Band (density Scales)
open FirstScale (growth duration)
open WeightedStep (MovingSource Course extend extend_on)

variable {L E α ε R k K : ℝ} {φ : ℝ → ℝ} {m : ℕ}
  (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)
  (A : Motion L E) (b c : ℕ)

theorem moving_source (hK : 0 ≤ K) (hk : |k| ≤ K) (N : Course ε m A.s) :
    let P := A.clock α b c
    let O := observation w σ m
    MovingSource w L 1 A.f (scaleQ L) (duration A.c₀ A.f L) (growth A.f L) b c k
      (P.A0 O K k N) (P.sourceEarly K k N) (P.Aj K k N) N := by
  intro P O
  refine ⟨⟨P.A0_nonneg ..,P.early_nonneg ..,fun _ _ => P.Aj_nonneg ..⟩,?_,?_,?_⟩
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
    have ht' : t ∈ Icc A.s (0:ℝ) := ⟨ht.1,ht.2.trans (neg_nonpos.mpr A.time_pos.le)⟩
    have h := (P.early_le_iff K k N (P.early_nonneg K k N)).mp le_rfl ⟨t,ht'⟩ ht
    rw [height_finite hK,min_eq_left hk,Moving.A_components] at h
    simp only [jetNorm,extend_on N ht']
    exact h
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
    have ht' : t ∈ Icc A.s (0:ℝ) := ⟨A.early.le.trans ht.1,ht.2⟩
    have h := (P.A0_le_iff O K k N (P.A0_nonneg O K k N)).mp le_rfl ⟨t,ht'⟩ ht
    rw [Moving.num,height_finite hK,min_eq_left hk] at h
    rw [extend_on N ht']
    exact h
  · intro j _
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
    have ht' : t ∈ Icc A.s (0:ℝ) := ⟨A.early.le.trans ht.1,ht.2⟩
    have h := (P.Aj_le_iff K k N j (P.Aj_nonneg K k N j)).mp le_rfl ⟨t,ht'⟩ ht
    rw [Moving.num,height_finite hK,min_eq_left hk] at h
    rw [jetNorm,extend_on N ht']
    exact h

end GsqgSingular.LateGraph.Motion
