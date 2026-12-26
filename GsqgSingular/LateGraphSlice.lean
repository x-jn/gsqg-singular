/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphVelocity

@[expose] public section

/-!
# Local-in-time estimates on the full moving lattice
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateGraph.Moving
open Horizontal Horizontal.VerticalJet Horizontal.Capped

variable {E : Set ℝ} [CompactSpace E] {m : ℕ}
  {K k C : ℝ} {G : Grid} (P : Moving) (U : Set ℝ)

theorem slice_transfer (hC : 0 ≤ C) (u v : C(P.Time,Jet E m)) (K k : ℝ)
    (h : ∀ t : P.Time, (t:ℝ) ∈ U → A 1 k (u t) ≤ C * A 1 k (v t)) :
    P.slice U K k u ≤ C * P.slice U K k v := by
  refine P.slice_le (mul_nonneg hC (P.slice_bounds ..).1) fun t ht => ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left ((P.slice_bounds U K k v).2.2 t ht) hC)
  change P.factorAt K k t * _ ≤ C * (P.factorAt K k t * A 1 k (v t))
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (h t ht) (P.factorAt_pos ..).le

theorem sliceMass_transfer (hC : 0 ≤ C) (u v : P.Paths G K E m)
    (h : ∀ j, ∀ t : P.Time, (t:ℝ) ∈ U →
      A 1 (G.freq j) (coeff u j t) ≤ C * A 1 (G.freq j) (coeff v j t)) :
    P.sliceMass U u ≤ C * P.sliceMass U v :=
  hasSum_le (fun j => P.slice_transfer U hC _ _ _ _ (h j))
    (P.slice_summable U u).hasSum ((P.slice_summable U v).hasSum.mul_left C)

namespace Diagonal
variable {P} (F H : Diagonal P E m)

theorem slice_bound (u : P.Paths G K E m) :
    P.sliceMass U (F.act G K u) ≤ F.cost * P.sliceMass U u := by
  refine P.sliceMass_transfer U F.nonneg _ _ fun j t _ => ?_
  rw [F.coefficient]
  exact F.bound _ _ _

theorem close_slice (hC : 0 ≤ C) (h : F.Close H C) (u : P.Paths G K E m) :
    P.sliceMass U (F.act G K u - H.act G K u) ≤ C * P.sliceMass U u := by
  refine P.sliceMass_transfer U hC _ _ fun j t _ => ?_
  rw [coeff_sub,F.coefficient,H.coefficient]
  exact h _ _ _

theorem clock_slice (σ : C(P.Time,ℂ)) (hC : 0 ≤ C)
    (h : ∀ k v, ∀ t : P.Time, (t:ℝ) ∈ U →
      A 1 k (F.atMode k v t - σ t • H.atMode k v t) ≤ C * A 1 k (v t))
    (u : P.Paths G K E m) :
    P.sliceMass U (F.act G K u -
      (clock G (ENNReal.ofReal K) P.W E m σ).map (H.act G K u)) ≤ C * P.sliceMass U u := by
  refine P.sliceMass_transfer U hC _ _ fun j t ht => ?_
  rw [coeff_sub,sub_apply,clock_coeff,F.coefficient,H.coefficient]
  exact h _ _ _ ht

end Diagonal
end GsqgSingular.LateGraph.Moving
