/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# The actual frequencies and amplitude degrees of a graph polynomial

Each factor in a nonlinear interaction carries its own positive amplitude
degree and a nonzero integer frequency. An interaction may have frequency
zero. The amplitude derivative will determine the zero mode of the graph.
-/

noncomputable section

namespace GsqgSingular.Carrier
open Finset

/-- Possible frequencies at homogeneous degree j, including the potential's mean. -/
def shell (j : ℕ) : Finset ℤ :=
  (Icc (-(j : ℤ)) j).filter fun k => k ≡ (j : ℤ) [ZMOD 2]

/-- Frequencies of the graph itself. -/
def harmonics (j : ℕ) := (shell j).erase 0

/-- The support of the displacement polynomial through degree p. -/
def pairs (p : ℕ) : Finset (ℕ × ℤ) :=
  ((Icc 1 p) ×ˢ (Icc (-(p : ℤ)) p)).filter fun a => a.2 ∈ harmonics a.1

abbrev Word (n : ℕ) := Fin n → ℕ × ℤ

def tuples (p n : ℕ) : Finset (Word n) := Fintype.piFinset fun _ => pairs p

def degree {n : ℕ} (v : Word n) := ∑ i, (v i).1

def freq {n : ℕ} (v : Word n) := ∑ i, (v i).2

def fiber (p n j : ℕ) (k : ℤ) :=
  (tuples p n).filter fun v => degree v = j ∧ freq v = k

variable {p n j : ℕ} {k : ℤ} {v : Word n}

theorem mem_shell : k ∈ shell j ↔ |k| ≤ (j : ℤ) ∧ k ≡ (j : ℤ) [ZMOD 2] := by
  simp only [shell, mem_filter, mem_Icc, abs_le]

theorem mem_harmonics : k ∈ harmonics j ↔ k ≠ 0 ∧ k ∈ shell j :=
  mem_erase

theorem mem_pairs {a : ℕ × ℤ} : a ∈ pairs p ↔
    1 ≤ a.1 ∧ a.1 ≤ p ∧ a.2 ∈ harmonics a.1 := by
  simp only [pairs, mem_filter, mem_product, mem_Icc,mem_harmonics,mem_shell,abs_le,Int.ModEq]
  omega

theorem mem_tuples : v ∈ tuples p n ↔ ∀ i, v i ∈ pairs p :=
  Fintype.mem_piFinset

theorem mem_fiber : v ∈ fiber p n j k ↔
    v ∈ tuples p n ∧ degree v = j ∧ freq v = k :=
  mem_filter

theorem shell_neg : -k ∈ shell j ↔ k ∈ shell j := by
  simp only [mem_shell, abs_neg, Int.ModEq]
  omega

theorem harmonics_neg : -k ∈ harmonics j ↔ k ∈ harmonics j := by
  simp only [mem_harmonics, shell_neg, neg_ne_zero]

theorem harmonics_one : harmonics 1 = {1, -1} := by
  ext k
  simp only [mem_harmonics, mem_shell, mem_insert, mem_singleton, abs_le, Int.ModEq]
  omega

theorem harmonics_two : harmonics 2 = {2, -2} := by
  ext k
  simp only [mem_harmonics, mem_shell, mem_insert, mem_singleton, abs_le, Int.ModEq]
  omega

theorem tuple_degrees (h : v ∈ tuples p n) : n ≤ degree v ∧ degree v ≤ p * n := by
  constructor
  · have hi := sum_le_sum (s := univ)
      (fun i _ => (mem_pairs.mp (mem_tuples.mp h i)).1)
    simpa [degree] using hi
  · have hi := sum_le_sum (s := univ)
      (fun i _ => (mem_pairs.mp (mem_tuples.mp h i)).2.1)
    simpa [degree, Nat.mul_comm] using hi

theorem tuple_lt (h : v ∈ tuples p n) (hn : 2 ≤ n) (i : Fin n) :
    (v i).1 < degree v := by
  have hs : (n-1) ≤ ∑ a ∈ univ.erase i, (v a).1 := by
    have h' := sum_le_sum (s := univ.erase i)
      (fun a _ => (mem_pairs.mp (mem_tuples.mp h a)).1)
    simpa [card_erase_of_mem (mem_univ i)] using h'
  rw [degree, ← add_sum_erase _ _ (mem_univ i)]
  omega

theorem tuple_shell (h : v ∈ tuples p n) : freq v ∈ shell (degree v) := by
  have ht (i : Fin n) := mem_shell.mp (mem_harmonics.mp
    (mem_pairs.mp (mem_tuples.mp h i)).2.2).2
  rw [mem_shell, freq, degree, Nat.cast_sum]
  constructor
  · exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (ht i).1)
  · generalize (univ : Finset (Fin n)) = s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi, sum_insert hi]
      exact (ht i).2.add ih

theorem fiber_shell (h : v ∈ fiber p n j k) : k ∈ shell j := by
  obtain ⟨hu,hj,hk⟩ := mem_fiber.mp h
  rw [← hj, ← hk]
  exact tuple_shell hu

theorem fiber_lt (h : v ∈ fiber p n j k) (hn : 2 ≤ n) (i : Fin n) :
    (v i).1 < j := by
  obtain ⟨hu,hj,_⟩ := mem_fiber.mp h
  exact hj ▸ tuple_lt hu hn i

/-- Degree j uses only degrees strictly smaller than j, even if we
start with the final polynomial. -/
theorem fiber_stable (hn : 2 ≤ n) (hp : j-1 ≤ p) :
    fiber p n j k = fiber (j-1) n j k := by
  ext v
  constructor
  · intro h
    obtain ⟨hu,hj,hk⟩ := mem_fiber.mp h
    refine mem_fiber.mpr ⟨mem_tuples.mpr fun i => ?_,hj,hk⟩
    have hi := mem_pairs.mp (mem_tuples.mp hu i)
    exact mem_pairs.mpr ⟨hi.1, Nat.le_sub_one_of_lt (fiber_lt h hn i),hi.2.2⟩
  · intro h
    obtain ⟨hu,hj,hk⟩ := mem_fiber.mp h
    refine mem_fiber.mpr ⟨mem_tuples.mpr fun i => ?_,hj,hk⟩
    have hi := mem_pairs.mp (mem_tuples.mp hu i)
    exact mem_pairs.mpr ⟨hi.1, hi.2.1.trans hp,hi.2.2⟩

/-- Negate the frequencies, preserving the degrees and tuple order. -/
def reverseFreq (v : Word n) : Word n := fun i => ((v i).1,-(v i).2)

@[simp] theorem reverseFreq_twice (v : Word n) : reverseFreq (reverseFreq v) = v := by
  funext i
  simp [reverseFreq]

@[simp] theorem degree_reverseFreq (v : Word n) : degree (reverseFreq v) = degree v := rfl

@[simp] theorem freq_reverseFreq (v : Word n) : freq (reverseFreq v) = -freq v := by
  simp [freq,reverseFreq,sum_neg_distrib]

theorem reverseFreq_fiber (h : v ∈ fiber p n j k) :
    reverseFreq v ∈ fiber p n j (-k) := by
  obtain ⟨hu,hj,hk⟩ := mem_fiber.mp h
  refine mem_fiber.mpr ⟨mem_tuples.mpr fun i => ?_,hj,by rw [freq_reverseFreq,hk]⟩
  simpa only [mem_pairs, reverseFreq, harmonics_neg] using mem_tuples.mp hu i

theorem sum_fiber_neg {A : Type*} [AddCommMonoid A] (p n j : ℕ) (k : ℤ)
    (f : Word n → A) :
    ∑ v ∈ fiber p n j (-k), f v = ∑ v ∈ fiber p n j k, f (reverseFreq v) := by
  symm
  apply sum_bij' (fun v _ => reverseFreq v) (fun v _ => reverseFreq v)
  · exact fun _ h => reverseFreq_fiber h
  · intro v hv
    simpa only [neg_neg] using reverseFreq_fiber hv
  · exact fun v _ => reverseFreq_twice v
  · exact fun v _ => reverseFreq_twice v
  · exact fun _ _ => rfl

end GsqgSingular.Carrier
