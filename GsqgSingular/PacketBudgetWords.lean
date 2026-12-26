/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetMajorant
public import GsqgSingular.CarrierIndex
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# From carrier words to the absolute potential remainder

The indices and fibers below are those of the graph recurrence.
Column aggregation includes frequency zero. Multiplication by a
horizontal derivative is a separate operation.
-/

noncomputable section
namespace GsqgSingular.PacketBudget

open Real Filter Finset

abbrev wordCost := (n : ℕ) → Carrier.Word n → ℝ

def wordMass (p : ℕ) (M : wordCost) (n j : ℕ) :=
  ∑ v ∈ (Carrier.tuples p (n+2)).filter (fun v => Carrier.degree v = j), M (n+2) v

theorem wordMass_nonneg {p : ℕ} {M : wordCost}
    (hM : ∀ n ≥ 2, ∀ v ∈ Carrier.tuples p n, 0 ≤ M n v) (n j : ℕ) :
    0 ≤ wordMass p M n j :=
  sum_nonneg fun v hv => hM _ (by omega) v (mem_filter.mp hv).1

theorem wordMass_support (p : ℕ) (M : wordCost) : inDegrees p (wordMass p M) := by
  intro n j h
  by_contra hn
  apply h
  refine sum_eq_zero fun v hv => ?_
  obtain ⟨ht,rfl⟩ := mem_filter.mp hv
  exact (hn (Carrier.tuple_degrees ht)).elim

theorem wordMass_shell (p : ℕ) (M : wordCost) (n j : ℕ) :
    wordMass p M n j = ∑ k ∈ Carrier.shell j,
      ∑ v ∈ Carrier.fiber p (n+2) j k, M (n+2) v := by
  let s := (Carrier.tuples p (n+2)).filter (fun v => Carrier.degree v = j)
  have ht : ∀ v ∈ s, Carrier.freq v ∈ Carrier.shell j := by
    intro v hv
    obtain ⟨h₀,h₁⟩ := mem_filter.mp hv
    rw [← h₁]
    exact Carrier.tuple_shell h₀
  change (∑ v ∈ s, M (n+2) v) = _
  rw [← sum_fiberwise_of_maps_to ht]
  exact sum_congr rfl fun k _ => by simp only [s,Carrier.fiber,filter_filter]

theorem wordMass_row (p : ℕ) (M : wordCost) (n : ℕ) (x : ℝ) :
    ∑ j ∈ range (p*(n+2)+1), x^j * wordMass p M n j =
      ∑ v ∈ Carrier.tuples p (n+2), x^Carrier.degree v * M (n+2) v := by
  have ht : ∀ v ∈ Carrier.tuples p (n+2), Carrier.degree v ∈ range (p*(n+2)+1) :=
    fun _ hv => mem_range.mpr (Nat.lt_succ_of_le (Carrier.tuple_degrees hv).2)
  rw [← sum_fiberwise_of_maps_to ht (fun v => x^Carrier.degree v * M (n+2) v)]
  refine sum_congr rfl fun j _ => ?_
  rw [wordMass,mul_sum]
  exact sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2]

theorem word_product (p n : ℕ) (X : ℕ × ℤ → ℝ) (x : ℝ) :
    ∑ v ∈ Carrier.tuples p n, x^Carrier.degree v * ∏ i, X (v i) =
      (∑ z ∈ Carrier.pairs p, x^z.1 * X z)^n := by
  rw [sum_pow']
  refine sum_congr rfl fun v _ => ?_
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,Carrier.degree]

theorem pair_input {p : ℕ} {μ B : ℝ} {A X : ℕ × ℤ → ℝ} (hμ : 0 < μ) (hB : 0 ≤ B)
    (h : ∀ z ∈ Carrier.pairs p, X z ≤ A z * μ⁻¹^(z.1-1)) :
    ∑ z ∈ Carrier.pairs p, (B*μ)^z.1 * X z ≤
      (∑ z ∈ Carrier.pairs p, B^z.1 * A z) * μ := by
  rw [sum_mul]
  refine sum_le_sum fun z hz => (mul_le_mul_of_nonneg_left
    (h z hz) (by positivity : 0 ≤ (B*μ)^z.1)).trans_eq ?_
  have hs := (Carrier.mem_pairs.mp hz).1
  rw [mul_pow,show μ^z.1 = μ^(z.1-1)*μ by rw [← pow_succ,Nat.sub_add_cancel hs],inv_pow]
  field_simp

theorem word_row_bound {p m : ℕ} {M : wordCost} {X : ℕ × ℤ → ℝ}
    {B μ C T : ℝ} (hμ : 0 ≤ μ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hX : ∀ z ∈ Carrier.pairs p, 0 ≤ X z)
    (hM : ∀ n ≥ 2, ∀ v ∈ Carrier.tuples p n,
      M n v ≤ C * ((n:ℝ)+1)^m * ∏ i, X (v i))
    (hsmall : ∑ z ∈ Carrier.pairs p, (B*μ)^z.1 * X z ≤ T*μ) (n : ℕ) :
    ∑ j ∈ range (p*(n+2)+1), (B*μ)^j * wordMass p M n j ≤
      C * ((n:ℝ)+3)^m * (T*μ)^(n+2) := by
  have h₀ : 0 ≤ ∑ z ∈ Carrier.pairs p, (B*μ)^z.1 * X z :=
    sum_nonneg fun z hz => mul_nonneg (by positivity) (hX z hz)
  rw [wordMass_row]
  calc
    _ ≤ C * ((n:ℝ)+3)^m * ∑ v ∈ Carrier.tuples p (n+2),
        (B*μ)^Carrier.degree v * ∏ i, X (v i) := by
      rw [mul_sum]
      refine sum_le_sum fun v hv => ?_
      have hm := hM (n+2) (by omega) v hv
      rw [show ((n+2:ℕ):ℝ)+1 = (n:ℝ)+3 by push_cast; ring] at hm
      rw [mul_left_comm (C*_)]
      exact mul_le_mul_of_nonneg_left hm (by positivity)
    _ ≤ _ := by
      rw [word_product]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ hsmall _) (by positivity)

/-- The quadratic size condition on the carrier input uses only the
sum of first-order majorants. The norm-dependent C and m are arbitrary. -/
theorem word_defect {p m : ℕ} {M : wordCost} {X : ℕ × ℤ → ℝ}
    {B L C T : ℝ} (hL : 1 ≤ L) (hp : 1 ≤ p)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hT : 0 ≤ T) (hs : T*L^(-40:ℝ) ≤ 1/2)
    (hX : ∀ z ∈ Carrier.pairs p, 0 ≤ X z)
    (hM₀ : ∀ n ≥ 2, ∀ v ∈ Carrier.tuples p n, 0 ≤ M n v)
    (hM : ∀ n ≥ 2, ∀ v ∈ Carrier.tuples p n,
      M n v ≤ C * ((n:ℝ)+1)^m * ∏ i, X (v i))
    (hsmall : ∑ z ∈ Carrier.pairs p, (B*L^(-40:ℝ))^z.1 * X z ≤ T*L^(-40:ℝ))
    {r : ℝ} (hr : 0 ≤ r) (hr₀ : r ≤ L^(-78:ℝ)) :
    let w := weighted B (column (wordMass p M))
    Summable (fun i => r^(i+(p+1)) * w (i+(p+1))) ∧
    ∑' i, r^(i+(p+1)) * w (i+(p+1)) ≤ majorant p m C T * r^2 * L^defect p :=
  polynomial_defect hL hp hB hC hT hs (wordMass_nonneg hM₀) (wordMass_support p M)
    (word_row_bound (Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _).le
      hB hC hX hM hsmall) hr hr₀
end GsqgSingular.PacketBudget
