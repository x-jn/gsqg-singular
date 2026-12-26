/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentWeights
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

@[expose] public section

/-!
# Finite majorants and the exact residual index set
-/

noncomputable section
open Finset
namespace GsqgSingular.BareTangent

def coefficient (P : ℝ) (i : ℕ) := 2 * (2*P)^i * (catalan i : ℝ)

def grid (n : ℕ) := range (n+1) ×ˢ range (n+1)

def tail (n : ℕ) := (grid n).filter fun p => n ≤ p.1+p.2

variable {P : ℝ} {i j n : ℕ}

@[simp] theorem coefficient_zero (P : ℝ) : coefficient P 0 = 2 := by simp [coefficient]

theorem coefficient_nonneg (hP : 0 ≤ P) (i : ℕ) : 0 ≤ coefficient P i := by
  unfold coefficient
  positivity

theorem coefficient_succ (P : ℝ) (n : ℕ) :
    coefficient P (n+1) =
      P * ∑ p ∈ antidiagonal n, coefficient P p.1 * coefficient P p.2 := by
  unfold coefficient
  rw [catalan_succ', Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro p hp
  rw [Nat.cast_mul, ← mem_antidiagonal.mp hp, pow_succ, pow_add]
  ring

theorem coefficient_le (hP : 0 ≤ P) (i : ℕ) : coefficient P i ≤ 2 * (8*P)^i := by
  have h : catalan i ≤ 4^i := by
    rw [catalan_eq_centralBinom_div]
    exact (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow _)
  unfold coefficient
  refine (mul_le_mul_of_nonneg_left (show (catalan i:ℝ) ≤ (4:ℝ)^i by exact_mod_cast h)
    (by positivity : 0 ≤ 2*(2*P)^i)).trans_eq ?_
  rw [mul_assoc, ← mul_pow]
  ring

theorem coefficient_sum (hP : 0 ≤ P) (hp : 8*P ≤ 1/2) (n : ℕ) :
    ∑ i ∈ range (n+1), coefficient P i ≤ 4 := by
  refine (sum_le_sum (fun i _ => coefficient_le hP i)).trans ?_
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_zero, mul_one]
    simp_rw [pow_succ, ← mul_assoc (2:ℝ) _ (8*P)]
    rw [← Finset.sum_mul]
    linarith [mul_le_mul ih hp (by positivity) (by norm_num)]

theorem mem_tail {p : ℕ × ℕ} :
    p ∈ tail n ↔ p.1 ≤ n ∧ p.2 ≤ n ∧ n ≤ p.1+p.2 := by
  simp [tail, grid, and_assoc]

theorem tail_card (n : ℕ) : (tail n).card ≤ (n+1)^2 := by
  exact (Finset.card_filter_le _ _).trans_eq (by simp [grid, sq])

theorem tail_sum (hP : 0 ≤ P) (hp : 8*P ≤ 1) (n : ℕ) :
    ∑ p ∈ tail n, coefficient P p.1 * coefficient P p.2 ≤
      4 * ((n:ℝ)+1)^2 * (8*P)^n := by
  have h (p : ℕ × ℕ) (hmem : p ∈ tail n) :
      coefficient P p.1 * coefficient P p.2 ≤ 4 * (8*P)^n := by
    refine (mul_le_mul (coefficient_le hP _) (coefficient_le hP _)
      (coefficient_nonneg hP _) (by positivity)).trans ?_
    have ht := pow_le_pow_of_le_one (by positivity : 0 ≤ 8*P)
      hp (mem_tail.mp hmem).2.2
    rw [pow_add] at ht
    linarith
  refine (sum_le_sum h).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hcard : ((tail n).card:ℝ) ≤ ((n:ℝ)+1)^2 := by exact_mod_cast tail_card n
  exact (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 4*(8*P)^n)).trans_eq (by ring)

theorem split_grid {E : Type*} [AddCommMonoid E] (F : ℕ × ℕ → E) (n : ℕ) :
    ∑ p ∈ grid n, F p =
      (∑ k ∈ range n, ∑ p ∈ antidiagonal k, F p) + ∑ p ∈ tail n, F p := by
  have hdis : (↑(range n) : Set ℕ).PairwiseDisjoint (fun k => antidiagonal k) := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr ?_
    intro p hi hj
    exact hij ((mem_antidiagonal.mp hi).symm.trans (mem_antidiagonal.mp hj))
  have he : (range n).biUnion (fun k => antidiagonal k) =
      (grid n).filter (fun p => ¬ n ≤ p.1+p.2) := by
    ext p
    simp only [mem_biUnion, mem_range, mem_antidiagonal, mem_filter, grid,
      mem_product, Nat.lt_succ_iff]
    constructor
    · rintro ⟨k,hk,hk'⟩
      omega
    · intro h
      exact ⟨p.1+p.2,by omega,rfl⟩
  rw [← sum_biUnion hdis, he, add_comm]
  exact (sum_filter_add_sum_filter_not (grid n) (fun p => n ≤ p.1+p.2) F).symm

end GsqgSingular.BareTangent
