/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphTraceSum
public import GsqgSingular.LateGraphNormMask
public import GsqgSingular.Horizontal.LatticeProjection

@[expose] public section

/-!
# Linear multipliers on the moving lattice

Pointwise bounds in the total order norm give bounded operators and
bounds on their differences, for the same cap on every time slice.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 580000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateGraph.Moving
open Horizontal Horizontal.VerticalJet Horizontal.Capped PacketBudget

variable {E : Set ℝ} [CompactSpace E] {m : ℕ}
  {K k C : ℝ} {G : Grid} {P : Moving}

structure Diagonal (P : Moving) (E : Set ℝ) [CompactSpace E] (m : ℕ) where
  atMode : ℝ → C(P.Time,Jet E m) →ₗ[ℂ] C(P.Time,Jet E m)
  cost : ℝ
  nonneg : 0 ≤ cost
  bound : ∀ k u t, A 1 k (atMode k u t) ≤ cost * A 1 k (u t)

theorem weight_transfer (hC : 0 ≤ C) (u v : C(P.Time,Jet E m)) (K k : ℝ)
    (hb : ∀ t, A 1 k (u t) ≤ C * A 1 k (v t)) :
    weight P.W (ENNReal.ofReal K) k u ≤ C * weight P.W (ENNReal.ofReal K) k v := by
  refine P.weight_le (mul_nonneg hC (weight_nonneg ..)) fun t => ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (P.work_le K k v t) hC)
  change P.factorAt K k t * _ ≤ C * (P.factorAt K k t * A 1 k (v t))
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hb t) (P.factorAt_pos ..).le

namespace Diagonal
variable (F H : Diagonal P E m)

def transform (G : Grid) (K : ℝ) :
    Transform G (ENNReal.ofReal K) (ENNReal.ofReal K) P.W P.W E m m where
  symbol j := F.atMode (G.freq j)
  cost := F.cost
  nonneg := F.nonneg
  bound j v := weight_transfer F.nonneg _ _ _ _ (F.bound (G.freq j) v)

def act (G : Grid) (K : ℝ) : P.Paths G K E m →L[ℂ] P.Paths G K E m :=
  (F.transform G K).map

theorem coefficient (u : P.Paths G K E m) (j : ℤ) :
    coeff (F.act G K u) j = F.atMode (G.freq j) (coeff u j) :=
  (F.transform G K).coefficient u j

theorem norm_act (G : Grid) (K : ℝ) : ‖F.act G K‖ ≤ F.cost :=
  (F.transform G K).norm_map

theorem norm_apply (u : P.Paths G K E m) : ‖F.act G K u‖ ≤ F.cost * ‖u‖ :=
  (F.transform G K).bound_apply u

def minus : Diagonal P E m where
  atMode k := F.atMode k - H.atMode k
  cost := F.cost + H.cost
  nonneg := add_nonneg F.nonneg H.nonneg
  bound k v t := by
    change A 1 k (F.atMode k v t - H.atMode k v t) ≤ _
    rw [sub_eq_add_neg,← neg_one_smul ℂ,add_mul]
    refine (A_add zero_le_one _ _ _).trans (add_le_add (F.bound k v t) ?_)
    rw [A_smul,norm_neg,norm_one,one_mul]
    exact H.bound k v t

theorem minus_act (u : P.Paths G K E m) :
    (F.minus H).act G K u = F.act G K u - H.act G K u := by
  refine Capped.ext fun j => ?_
  rw [coeff_sub,F.coefficient,H.coefficient,coefficient]
  rfl

def Close (C : ℝ) := ∀ k v t,
  A 1 k (F.atMode k v t - H.atMode k v t) ≤ C * A 1 k (v t)

theorem close_bound (hC : 0 ≤ C) (h : F.Close H C) (u : P.Paths G K E m) :
    ‖F.act G K u - H.act G K u‖ ≤ C * ‖u‖ := by
  refine hasSum_le ?_ (hasSum_weight _) ((hasSum_weight u).mul_left C)
  intro j
  rw [coeff_sub,F.coefficient,H.coefficient]
  exact weight_transfer hC _ _ _ _ (h (G.freq j) (coeff u j))

def ShiftBound (C : ℝ) := ∀ k ξ u t,
  A 1 (k+ξ) (F.atMode (k+ξ) u t - F.atMode k u t) ≤
    C * |ξ| * (1+|ξ|)^(m+1) * A 1 k (u t)

theorem minus_shift (h : F.ShiftBound C)
    (hh : ∀ k k', H.atMode k = H.atMode k') :
    (F.minus H).ShiftBound C := by
  intro k ξ u t
  change A 1 (k+ξ) ((F.atMode (k+ξ) u t - H.atMode (k+ξ) u t) -
    (F.atMode k u t - H.atMode k u t)) ≤ _
  rw [hh (k+ξ) k,sub_sub_sub_cancel_right]
  exact h k ξ u t

end Diagonal
end GsqgSingular.LateGraph.Moving
