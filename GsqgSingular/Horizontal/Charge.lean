/- Jianuo Xu, 2026. CC BY 4.0.
   The maximum-frequency argument and the multinomial count use ideas from
   Gsqg/TameNorm.lean and Gsqg/ModeCount.lean in https://github.com/x-jn/gsqg-blowup,
   commit 5315524442723829cee65b04dccfa85617ac1f0a (CC BY 4.0). -/
module

public import GsqgSingular.Horizontal.Total
public import Mathlib.Data.Nat.Choose.Multinomial

@[expose] public section

/-!
# Reserving one input for the total-order estimate (nl:total)

When a horizontal power remains, assign all horizontal powers to a
maximum-frequency input. Every other input then has at least one order
to spare. If no power remains, choose a most differentiated input.
This gives a polynomial cost of degree m in the number of inputs.
-/

noncomputable section
open Set Finset
namespace GsqgSingular.Horizontal
open VerticalJet

variable {ι : Type*} [Fintype ι] [Nonempty ι] {ω : ℝ} {m h : ℕ}

theorem exists_free (hω : 0 ≤ ω) (k : ι → ℝ) (j : ι → ℕ)
    (hm : 0 < m) (hj : (∑ i, j i) + h ≤ m) :
    ∃ i, j i + h ≤ m ∧ (∀ a, a ≠ i → j a + 1 ≤ m) ∧
      P ω (∑ a, k a) ^ h ≤ (Fintype.card ι + 1 : ℝ) ^ h * P ω (k i) ^ h := by
  classical
  have hs (i : ι) : j i ≤ ∑ a, j a := single_le_sum (f := j)
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  by_cases hh : h = 0
  · obtain ⟨i,hi,hmax⟩ := exists_max_image univ j univ_nonempty
    refine ⟨i, (Nat.add_le_add_right (hs i) h).trans hj, ?_, by simp [hh]⟩
    intro a ha
    have hboth : j i + j a ≤ ∑ b, j b := by
      rw [← add_sum_erase _ _ hi]
      exact Nat.add_le_add_left (single_le_sum (f := j) (fun _ _ => Nat.zero_le _)
        (mem_erase.mpr ⟨ha, mem_univ a⟩)) _
    have := hmax a (mem_univ a)
    omega
  obtain ⟨i, _, hmax⟩ := exists_max_image univ (fun a => |k a|) univ_nonempty
  refine ⟨i, (Nat.add_le_add_right (hs i) h).trans hj, fun a _ => ?_, ?_⟩
  · have := hs a
    omega
  · have hb : |∑ a, k a| ≤ Fintype.card ι * |k i| := by
      refine (Finset.abs_sum_le_sum_abs ..).trans ?_
      simpa using Finset.sum_le_sum hmax
    rw [← mul_pow]
    apply pow_le_pow_left₀ (P_nonneg hω _)
    unfold P
    nlinarith only [mul_le_mul_of_nonneg_left hb hω, Nat.cast_nonneg (α := ℝ) (Fintype.card ι),
      mul_nonneg hω (abs_nonneg (k i))]

/-- Bound a single differentiated term given the free-input estimate
for each permissible choice of the distinguished factor. -/
theorem free_weight (hω : 0 ≤ ω) (k : ι → ℝ) (j : ι → ℕ)
    (hm : 0 < m) (hj : (∑ i, j i) + h ≤ m) {X B : ℝ} (hX : 0 ≤ X)
    (hb : ∀ i, j i + h ≤ m → (∀ a, a ≠ i → j a + 1 ≤ m) →
      P ω (k i) ^ h * X ≤ B) :
    P ω (∑ i, k i) ^ h * X ≤ (Fintype.card ι + 1 : ℝ) ^ h * B := by
  obtain ⟨i, hi, ha, hp⟩ := exists_free hω k j hm hj
  refine (mul_le_mul_of_nonneg_right hp hX).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb i hi ha) (by positivity)

variable [DecidableEq ι] {E : Set ℝ} [CompactSpace E]

/-- Index none counts derivatives on the fixed profile. Index some i
counts derivatives on the ith input. -/
def distributions (ι : Type*) [Fintype ι] [DecidableEq ι] (r : ℕ) :
    Finset (Option ι → ℕ) := piAntidiag univ r

omit [Nonempty ι] in
@[simp] theorem mem_distributions {a : Option ι → ℕ} {r : ℕ} :
    a ∈ distributions ι r ↔ (∑ i, a i) = r := by simp [distributions]

omit [Nonempty ι] in
theorem total_multiplicity (r : ℕ) :
    (∑ a ∈ distributions ι r, (Nat.multinomial univ a : ℝ)) =
      (Fintype.card ι + 1 : ℝ)^r := by
  simpa [distributions] using
    (Finset.sum_pow_eq_sum_piAntidiag (univ : Finset (Option ι)) (fun _ => (1:ℝ)) r).symm

/-- The multinomial sum in one coordinate of the differentiated graph.
The hypotheses evaluate each *undecorated* term, before its multiplicity. -/
theorem coord_of_free (hω : 0 ≤ ω) (k : ι → ℝ) (hm : 0 < m)
    {B : ℝ} {r : ℕ} (hr : r ≤ m) (F : (Option ι → ℕ) → ℂ)
    (hb : ∀ a ∈ distributions ι r, ∀ i, a (some i) + (m-r) ≤ m →
      (∀ l, l ≠ i → a (some l) + 1 ≤ m) → P ω (k i) ^ (m-r) * ‖F a‖ ≤ B) :
    P ω (∑ i, k i) ^ (m-r) *
      ‖∑ a ∈ distributions ι r, (Nat.multinomial univ a : ℂ) * F a‖ ≤
      (Fintype.card ι + 1 : ℝ)^m * B := by
  let N := (Fintype.card ι + 1 : ℝ)
  have he : N^m * B = (∑ a ∈ distributions ι r, (Nat.multinomial univ a : ℝ)) *
      (N^(m-r) * B) := by
    rw [total_multiplicity, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hr]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (P_nonneg hω _) _)).trans ?_
  rw [he, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [norm_mul, Complex.norm_natCast, mul_left_comm]
  have hs := mem_distributions.mp ha
  rw [Fintype.sum_option] at hs
  exact mul_le_mul_of_nonneg_left
    (free_weight hω k (fun i => a (some i)) hm (by omega : (∑ i, a (some i)) + (m-r) ≤ m)
      (norm_nonneg _) (hb a ha)) (Nat.cast_nonneg _)

/-- Sum over the vertical coordinates of the output. This uses the
actual vertical suprema and gives (m+1)(n+1)^m instead of (m+1)(n+1)^(2m). -/
theorem A_of_free (hω : 0 ≤ ω) (k : ι → ℝ) (hm : 0 < m)
    (u : Jet E m) {B : ℝ} (hB : 0 ≤ B) (F : (Option ι → ℕ) → E → ℂ)
    (he : ∀ r : Fin (m+1), ∀ y : E, coord E m r u y =
      ∑ a ∈ distributions ι r.val, (Nat.multinomial univ a : ℂ) * F a y)
    (hb : ∀ r : Fin (m+1), ∀ a ∈ distributions ι r.val, ∀ i,
      a (some i) + (m-r.val) ≤ m → (∀ l, l ≠ i → a (some l) + 1 ≤ m) →
      ∀ y : E, P ω (k i) ^ (m-r.val) * ‖F a y‖ ≤ B) :
    A ω (∑ i, k i) u ≤ (m+1 : ℝ) * (Fintype.card ι + 1 : ℝ)^m * B := by
  let N := (Fintype.card ι + 1 : ℝ)
  have hsum : (m+1 : ℝ) * N^m * B = ∑ _r : Fin (m+1), N^m * B := by
    rw [mul_assoc]
    simp
  rw [hsum, A]
  refine Finset.sum_le_sum fun r _ => ?_
  have hp := pow_pos (P_pos hω (∑ i, k i)) (m-r.val)
  rw [mul_comm, ← le_div_iff₀ hp]
  refine (ContinuousMap.norm_le _ (div_nonneg (mul_nonneg
    (pow_nonneg (by unfold N; positivity) _) hB) hp.le)).mpr fun y => ?_
  rw [le_div_iff₀ hp, mul_comm, he]
  exact coord_of_free hω k hm (Nat.le_of_lt_succ r.isLt) (fun a => F a y)
    (fun a ha i hi hl => hb r a ha i hi hl y)

end GsqgSingular.Horizontal
