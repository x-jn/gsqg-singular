/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphDiagonal
public import GsqgSingular.Horizontal.Cutoff
public import GsqgSingular.GraphKernelShift

@[expose] public section

/-!
# Horizontal scale in the order-one kernel

The physical kernel uses λ(s)k while the polynomial price uses k.
A scalar bound on λ and its reciprocal compares these two prices
without changing any exponential factor.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000
open Set
open scoped ENNReal
namespace GsqgSingular.LateGraph.Moving
open Horizontal Horizontal.VerticalJet Horizontal.Capped

variable {P : Moving} {ε : ℝ} {m : ℕ} {E : Set ℝ} [CompactSpace E]

structure Stretch (P : Moving) where
  lam : C(P.Time,ℝ)
  maxScale : ℝ
  large : 1 ≤ maxScale
  pos : ∀ t, 0 < lam t
  upper : ∀ t, lam t ≤ maxScale
  lower : ∀ t, 1 ≤ maxScale * lam t

theorem polynomial_compare {ν ω L : ℝ} (hL : 1 ≤ L) (h : ν ≤ L * ω) (k : ℝ) :
    Horizontal.P ν k ≤ L * Horizontal.P ω k := by
  unfold Horizontal.P
  rw [mul_add,mul_one,← mul_assoc]
  exact add_le_add hL (mul_le_mul_of_nonneg_right h (abs_nonneg k))

theorem A_compare {ν ω L : ℝ} (hL : 1 ≤ L) (hν : 0 ≤ ν) (hω : 0 ≤ ω)
    (h : ν ≤ L * ω) (k : ℝ) (v : Jet E m) :
    A ν k v ≤ L^m * A ω k v := by
  rw [A,A,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (pow_le_pow_left₀ (P_nonneg hν k) (polynomial_compare hL h k) _).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (Nat.sub_le _ _))
    (pow_nonneg (P_nonneg hω k) _)

namespace Stretch
variable (S : Stretch P)

def weights : Weights P.Time := {P.W with ω := S.lam,ω_pos := S.pos}

theorem nonneg : 0 ≤ S.maxScale := zero_le_one.trans S.large

theorem to_one (t : P.Time) (k : ℝ) (v : Jet E m) :
    A 1 k v ≤ S.maxScale^m * A (S.lam t) k v :=
  A_compare S.large zero_le_one (S.pos t).le (S.lower t) k v

theorem of_one (t : P.Time) (k : ℝ) (v : Jet E m) :
    A (S.lam t) k v ≤ S.maxScale^m * A 1 k v :=
  A_compare S.large (S.pos t).le zero_le_one (by rw [mul_one]; exact S.upper t) k v

def oneCost (m : ℕ) (b : ℝ) := S.maxScale^m * (b * 2^m * 8) * S.maxScale^m

theorem oneCost_nonneg {b : ℝ} (hb : 0 ≤ b) (m : ℕ) : 0 ≤ S.oneCost m b := by
  have := S.nonneg
  unfold oneCost
  positivity

theorem one_bound (t : P.Time) (k : ℝ) (u v : Jet E m) {b : ℝ} (hb : 0 ≤ b)
    (h : A (S.lam t) k v ≤ b * 2^m * 8 * A (S.lam t) k u) :
    A 1 k v ≤ S.oneCost m b * A 1 k u := by
  have := S.nonneg
  have h' := h.trans (mul_le_mul_of_nonneg_left (S.of_one t k u) (by positivity))
  exact (S.to_one t k v).trans ((mul_le_mul_of_nonneg_left h' (by positivity)).trans_eq
    (by unfold oneCost; ring))

variable (D : KernelData ε m)
abbrev Path (P : Moving) (ε : ℝ) (m : ℕ) := C(P.Time,Jet (domain ε) m)

def first (k : ℝ) : Path P ε m →ₗ[ℂ] Path P ε m :=
  (D.kernel S.weights (fun _ : Fin 1 => k)).toLinearMap 0 0

theorem first_eq (k : ℝ) (u : Path P ε m) :
    S.first D k u = D.kernel S.weights (fun _ : Fin 1 => k) (fun _ => u) := by
  change D.kernel S.weights (fun _ : Fin 1 => k) (Function.update 0 0 u) = _
  have h : Function.update (0 : Fin 1 → Path P ε m) 0 u = (fun _ => u) := by
    funext i
    rw [Subsingleton.elim i 0,Function.update_self]
  rw [h]

theorem first_bound (k : ℝ) (u : Path P ε m) (t : P.Time) :
    A 1 k (S.first D k u t) ≤ S.oneCost m D.cost * A 1 k (u t) := by
  rw [S.first_eq]
  apply S.one_bound t _ _ _ D.cost_nonneg
  have h := D.kernel_bound S.weights (fun _ : Fin 1 => k) (fun _ => u) t
  simpa only [Fin.sum_univ_one, Fin.prod_univ_one,Fintype.card_fin,Nat.cast_one,
    one_add_one_eq_two,pow_one] using! h

def kernel : Diagonal P (domain ε) m where
  atMode := S.first D
  cost := S.oneCost m D.cost
  nonneg := S.oneCost_nonneg D.cost_nonneg m
  bound := S.first_bound D

theorem kernel_eq (k : ℝ) (u : Path P ε m) :
    (S.kernel D).atMode k u =
      D.kernel S.weights (fun _ : Fin 1 => k) (fun _ => u) := S.first_eq D k u

theorem kernel_at (k : ℝ) (u : Path P ε m) (t : P.Time) :
    (S.kernel D).atMode k u t =
      (D.tuple (S.pos t).le (fun _ : Fin 1 => k) (fun _ => u t)).output := by
  rw [S.kernel_eq]
  rfl

theorem close {R : ℝ} (hR : 0 < R) (hsame : ∀ r, |r| ≤ R → D.χ r = 1)
    (hχ : ∀ r, D.χ r ∈ Icc (0:ℝ) 1) :
    (S.kernel D).Close (S.kernel D.full) (S.oneCost m (D.cutoffCost R)) := by
  intro k u t
  rw [S.kernel_eq,S.kernel_eq]
  apply S.one_bound t _ _ _ (D.cutoffCost_nonneg hR)
  have h := D.cutoff_kernel S.weights hR hsame hχ (fun _ : Fin 1 => k) (fun _ => u) t
  simpa only [Fin.sum_univ_one, Fin.prod_univ_one, Fintype.card_fin, Nat.cast_one,
    one_add_one_eq_two,pow_one] using! h

end Stretch
end GsqgSingular.LateGraph.Moving
