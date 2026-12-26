/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exterior composition for polynomial data

A finite Horner recursion evaluates the entire positive-degree increment.
Its Lipschitz bound is independent of the degree of the prescribed
exterior polynomial. No norm of the constant integration term occurs.
-/

noncomputable section
namespace GsqgSingular.SlowGraph

variable {X : Type*} [NormedAddCommGroup X]

structure ProductLaw (μ : X → X → X) (p : ℝ) : Prop where
  nonneg : 0 ≤ p
  bound : ∀ u v, ‖μ u v‖ ≤ p * ‖u‖ * ‖v‖
  sub_left : ∀ u v w, μ (u-v) w = μ u w - μ v w
  sub_right : ∀ u v w, μ u (v-w) = μ u v - μ u w

def horner (μ : X → X → X) (u : X) : ℕ → (ℕ → X) → X
  | 0, _ => 0
  | n+1, b => μ (b 0 + horner μ u n (fun i => b (i+1))) u

namespace ProductLaw
variable {μ : X → X → X} {p B a r : ℝ} {b : ℕ → X} (L : ProductLaw μ p)

include L

theorem increment_zero (n : ℕ) (b : ℕ → X) : horner μ 0 n b = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [horner]
    apply norm_le_zero_iff.mp
    exact (L.bound _ _).trans (by simp)

theorem difference (u v x y : X) :
    ‖μ u x - μ v y‖ ≤ p*‖u‖*‖x-y‖ + p*‖u-v‖*‖y‖ := by
  rw [← sub_add_sub_cancel (μ u x) (μ u y) (μ v y), ← L.sub_right, ← L.sub_left]
  exact (norm_add_le _ _).trans (add_le_add (L.bound _ _) (L.bound _ _))

omit L in
theorem shift {n : ℕ} (hb : ∀ i < n+1, ‖b i‖ ≤ B*a^i) :
    ∀ i < n, ‖b (i+1)‖ ≤ B*a*a^i := by
  intro i hi
  rw [mul_assoc, ← pow_succ']
  exact hb _ (Nat.succ_lt_succ hi)


theorem control (ha : 0 ≤ a) (hr : 0 ≤ r) (h : 2*p*a*r ≤ 1)
    (n : ℕ) (hB : 0 ≤ B) (hb : ∀ i < n, ‖b i‖ ≤ B*a^i) {x y : X}
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖horner μ x n b‖ ≤ 2*p*B*r ∧
    ‖horner μ x n b - horner μ y n b‖ ≤ 4*p*B*‖x-y‖ := by
  have hp := L.nonneg
  induction n generalizing B b with
  | zero =>
    simp only [horner, sub_zero, norm_zero]
    constructor <;> positivity
  | succ n ih =>
    let b' := fun i => b (i+1)
    obtain ⟨hn,hd⟩ := ih (b := b') (mul_nonneg hB ha) (shift hb)
    have hz : ‖b 0‖ ≤ B := by simpa using hb 0 (Nat.succ_pos _)
    have hv : ‖b 0 + horner μ x n b'‖ ≤ 2*B := by
      refine (norm_add_le _ _).trans ((add_le_add hz hn).trans ?_)
      nlinarith only [mul_le_mul_of_nonneg_right h hB]
    rw [horner, horner]
    constructor
    · refine (L.bound _ _).trans ?_
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hv hp) hx (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
    · refine (L.difference _ _ _ _).trans ?_
      rw [add_sub_add_left_eq_sub]
      have hmain := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hp)
        (norm_nonneg (x-y))
      have hrest := mul_le_mul (mul_le_mul_of_nonneg_left hd hp) hy
        (norm_nonneg _) (by positivity)
      refine (add_le_add hmain hrest).trans ?_
      nlinarith only [mul_le_mul_of_nonneg_right h
        (show 0 ≤ 2*p*B*‖x-y‖ by positivity)]

end ProductLaw

/-- Exact evaluation after a complex linear observation that preserves the product. -/
theorem horner_observe [NormedSpace ℂ X] {μ : X → X → X} (L : X →L[ℂ] ℂ)
    (h : ∀ u v, L (μ u v) = L u * L v) (x : X) (n : ℕ) (b : ℕ → X) :
    L (horner μ x n b) = ∑ i ∈ Finset.range n, L (b i) * L x ^ (i+1) := by
  induction n generalizing b with
  | zero => simp [horner]
  | succ n ih =>
    rw [horner, h, map_add, ih, Finset.sum_range_succ', add_mul,
      Finset.sum_mul, add_comm]
    simp only [Nat.zero_add, pow_one]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp [pow_succ, mul_assoc]

end GsqgSingular.SlowGraph
