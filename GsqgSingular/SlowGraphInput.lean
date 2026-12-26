/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphDuhamel

@[expose] public section

/-!
# Time-dependent frequency support of the prescribed field

Only the prescribed potential and its vertical derivatives are band
limited. The bound uses the instantaneous physical frequency and a
single summable majorant for all times.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000
open Set
open scoped ENNReal
namespace GsqgSingular.SlowGraph.Clock
open Causal Horizontal Horizontal.Capped Horizontal.VerticalJet

variable {T X : ℝ} {G : Grid} {E : Set ℝ} [CompactSpace E] {m : ℕ}
    (C : Clock T)

/-- In the paper X = 2Ξ. -/
def supportCost (m : ℕ) (X : ℝ) : ℝ := Real.exp (2*C.unit*X) * (1+X)^m

theorem supportCost_nonneg (m : ℕ) (hX : 0 ≤ X) : 0 ≤ C.supportCost m X :=
  mul_nonneg (Real.exp_pos _).le (pow_nonneg (by positivity) _)

theorem support_factor (m : ℕ) {k : ℝ} {t : Time T} (h : C.scale t * |k| ≤ X) :
    C.weights.factor k t * P (C.floorScale t) k ^ m ≤ C.supportCost m X := by
  rw [factor_eq, supportCost]
  refine mul_le_mul (Real.exp_monotone ?_)
    (pow_le_pow_left₀ (P_nonneg (C.floor_pos t).le _) ?_ _)
    (pow_nonneg (P_nonneg (C.floor_pos t).le _) _) (Real.exp_pos _).le
  · refine (mul_le_mul_of_nonneg_right (C.radius_le t) (abs_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num) C.unit_pos.le)
  · exact (P_mono (C.floor_le t) k).trans (add_le_add_right h 1)

theorem support_weight (hX : 0 ≤ X) (k : ℝ) (v : C(Time T, Jet E m))
    {A : ℝ} (hA : 0 ≤ A) (hb : ∀ t, ‖v t‖ ≤ A)
    (hs : ∀ t, X < C.scale t * |k| → v t = 0) :
    weight C.weights ∞ k v ≤ C.supportCost m X * A := by
  have hc := mul_nonneg (C.supportCost_nonneg m hX) hA
  rw [uncapped_weight]
  refine C.weights.envelope_le _ _ hc fun t => ?_
  rcases le_or_gt (C.scale t * |k|) X with h|h
  · refine (mul_le_mul_of_nonneg_left (A_le (C.floor_pos t).le k (v t))
      (C.weights.factor_pos k t).le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul (C.support_factor m h) (hb t) (norm_nonneg _)
      (C.supportCost_nonneg m hX)
  · rw [hs t h]
    simpa [Horizontal.A] using hc

/-- Concrete coefficient data, before entering the weighted Banach space. -/
structure Input (G : Grid) (E : Set ℝ) [CompactSpace E] (m : ℕ) (X : ℝ) where
  signal : ℤ → C(Time T, Jet E m)
  bound : ℤ → ℝ
  nonneg : ∀ j, 0 ≤ bound j
  sum : Summable bound
  frequency : 0 ≤ X
  control : ∀ j t, ‖signal j t‖ ≤ bound j
  support : ∀ j t, X < C.scale t * |G.freq j| → signal j t = 0

namespace Input
variable {C} (A : Input C G E m X)

theorem estimate (j : ℤ) :
    weight C.weights ∞ (G.freq j) (A.signal j) ≤ C.supportCost m X * A.bound j :=
  C.support_weight A.frequency _ _ (A.nonneg j) (A.control j) (A.support j)

theorem finite : Capped.Finite G ∞ C.weights A.signal :=
  Summable.of_nonneg_of_le (fun _ => weight_nonneg _ _ _ _) A.estimate
    (A.sum.mul_left (C.supportCost m X))

def path : C.Paths G E m := A.finite.toSpace

@[simp] theorem coefficient : coeff A.path = A.signal := A.finite.coefficient

theorem path_bound : ‖A.path‖ ≤ C.supportCost m X * ∑' j, A.bound j := by
  rw [path, Capped.Finite.norm, ← tsum_mul_left]
  exact Summable.tsum_le_tsum A.estimate A.finite (A.sum.mul_left _)

end Input
end GsqgSingular.SlowGraph.Clock
