/- Jianuo Xu, CC BY 4.0. -/
module
public import GsqgSingular.GlobalEnergyComparison

@[expose] public section

/-!
# Finite jumps in the comparison profile

Each interval uses its own elapsed time. A final right trace is allowed
even when no further interval is evolved. The growth budget uses the
sum of the logarithmic growth factors, with each jump charged once.
-/

noncomputable section
open MeasureTheory Set
open scoped Real ContDiff
namespace GsqgSingular.GlobalEnergy
open LocalComparison UniformDecay

variable {δ M : ℝ} {f g : Field}

theorem pair_flip (f g : Field) : pair f g = pair g f := by simp only [pair, mul_comm]

theorem pair_self (f : Field) : pair f f = mass f := by simp only [pair, mass, sq]

theorem mass_sub (hf : SmoothPeriodic f) (hg : SmoothPeriodic g) :
    mass (f - g) = mass f + mass g - 2 * pair f g := by
  rw [← pair_self, pair_sub (sub_reg hf hg) hf hg, pair_flip (f-g) f, pair_flip (f-g) g,
    pair_sub hf hf hg, pair_sub hg hf hg, pair_self, pair_self, pair_flip g f]
  ring

theorem size_sub (hδ : 0 < δ) (hf : SmoothPeriodic f) (hg : SmoothPeriodic g) :
    size δ (f - g) ≤ size δ f + size δ g := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (indices 6)
    (fun w => l2 (jet δ w f)) (fun w => l2 (jet δ w g))
  simp only [l2_sq, raw_sum hδ, Real.sqrt_sq
    (mul_nonneg hδ.le (size_nonneg _ _))] at hcs
  have h (w : Word) (_ : w ∈ indices 6) : mass (jet δ w (f - g)) ≤
      mass (jet δ w f) + mass (jet δ w g) + 2 * (l2 (jet δ w f) * l2 (jet δ w g)) := by
    rw [jet_sub hf hg, mass_sub (jet_reg hf _ _) (jet_reg hg _ _)]
    linarith only [(abs_le.mp (pair_le (jet_reg hf δ w) (jet_reg hg δ w))).1]
  have hs := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    raw_sum hδ, raw_sum hδ, raw_sum hδ] at hs
  apply le_of_mul_le_mul_left _ hδ
  apply le_of_sq_le_sq _ (mul_nonneg hδ.le (add_nonneg (size_nonneg _ _) (size_nonneg _ _)))
  linarith only [hs, hcs]

/-- The same width is used on the two sides of a jump. -/
theorem trace_le {q a b : Field} (hδ : 0 < δ)
    (hq : SmoothPeriodic q) (ha : SmoothPeriodic a) (hb : SmoothPeriodic b) :
    size δ (q - b) ≤ size δ (q - a) + size δ (b - a) := by
  rw [show q - b = q - a - (b - a) by abel]
  exact size_sub hδ (sub_reg hq ha) (sub_reg hb ha)

/-- Numerical upper envelope after i evolutions and i jumps. -/
def envelope (E : ℝ) (c r j : ℕ → ℝ) (i : ℕ) : ℝ :=
  (E + ∑ k ∈ Finset.range i, (r k + j k)) * Real.exp (∑ k ∈ Finset.range i, c k)

variable {N : ℕ} {y c r j : ℕ → ℝ}

private theorem envelope_step (hc : ∀ i < N, 0 ≤ c i)
    (hr : ∀ i < N, 0 ≤ r i) (hj : ∀ i < N, 0 ≤ j i) {i : ℕ} (hi : i < N) :
    (envelope (y 0) c r j i + r i) * Real.exp (c i) + j i ≤
      envelope (y 0) c r j (i+1) := by
  let A := ∑ k ∈ Finset.range i, c k
  have ha : 0 ≤ A :=
    Finset.sum_nonneg fun k hk => hc k ((Finset.mem_range.mp hk).trans hi)
  have h₁ := le_mul_of_one_le_right (hr i hi) (Real.one_le_exp ha)
  have h₂ := le_mul_of_one_le_right (hj i hi) (Real.one_le_exp (add_nonneg ha (hc i hi)))
  have h₃ := mul_le_mul_of_nonneg_right h₁ (Real.exp_pos (c i)).le
  rw [Real.exp_add] at h₂
  unfold envelope
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Real.exp_add]
  unfold A at h₂ h₃
  linarith only [h₂,h₃]


theorem envelope_mono (hy : 0 ≤ y 0) (hc : ∀ i < N, 0 ≤ c i)
    (hr : ∀ i < N, 0 ≤ r i) (hj : ∀ i < N, 0 ≤ j i) {i : ℕ} (hi : i ≤ N) :
    envelope (y 0) c r j i ≤ envelope (y 0) c r j N := by
  have hs := Finset.range_mono hi
  have h₁ := Finset.sum_le_sum_of_subset_of_nonneg (f := c) hs
    (fun k hk _ => hc k (Finset.mem_range.mp hk))
  have h₂ (k : ℕ) (hk : k ∈ Finset.range N) := add_nonneg
    (hr k (Finset.mem_range.mp hk)) (hj k (Finset.mem_range.mp hk))
  have h₃ := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => r k + j k) hs
    (fun k hk _ => h₂ k hk)
  exact mul_le_mul (add_le_add le_rfl h₃) (Real.exp_le_exp.mpr h₁)
    (Real.exp_pos _).le (add_nonneg hy (Finset.sum_nonneg h₂))

/-- The smallness test on every piece follows inductively from a
single budget, without needing an a priori bound after a jump. -/
theorem finite_budget (hy : 0 ≤ y 0) (hc : ∀ i < N, 0 ≤ c i)
    (hr : ∀ i < N, 0 ≤ r i) (hj : ∀ i < N, 0 ≤ j i)
    (hs : envelope (y 0) c r j N < 1)
    (hstep : ∀ i < N, (y i + r i) * Real.exp (c i) < 1 →
      y (i+1) ≤ (y i + r i) * Real.exp (c i) + j i) :
    (∀ i ≤ N, y i ≤ envelope (y 0) c r j N) ∧
    (∀ i < N, (y i + r i) * Real.exp (c i) ≤ envelope (y 0) c r j N) := by
  have hb (i : ℕ) (hi : i < N) (h : y i ≤ envelope (y 0) c r j i) :
      (y i + r i) * Real.exp (c i) + j i ≤ envelope (y 0) c r j (i+1) :=
    (add_le_add (mul_le_mul_of_nonneg_right (add_le_add h le_rfl)
      (Real.exp_pos _).le) le_rfl).trans (envelope_step hc hr hj hi)
  have hf (i : ℕ) (hi : i < N) (h : y i ≤ envelope (y 0) c r j i) :
      (y i + r i) * Real.exp (c i) ≤ envelope (y 0) c r j N :=
    (le_add_of_nonneg_right (hj i hi)).trans
      ((hb i hi h).trans (envelope_mono hy hc hr hj hi))
  have hall (i : ℕ) : i ≤ N → y i ≤ envelope (y 0) c r j i := by
    induction i with
    | zero => intro _; simp [envelope]
    | succ i ih =>
      intro hi
      have h := ih (Nat.le_of_succ_le hi)
      exact (hstep i hi ((hf i hi h).trans_lt hs)).trans (hb i hi h)
  exact ⟨fun i hi => (hall i hi).trans (envelope_mono hy hc hr hj hi),
    fun i hi => hf i hi (hall i hi.le)⟩

theorem exponential_budget (hM : 0 < M)
    (h₁ : y 0 + ∑ k ∈ Finset.range N, (r k + j k) ≤ Real.exp (-30 * M))
    (h₂ : ∑ k ∈ Finset.range N, c k ≤ 10 * M) :
    envelope (y 0) c r j N ≤ Real.exp (-20 * M) ∧ Real.exp (-20 * M) < 1 := by
  refine ⟨?_, Real.exp_lt_one_iff.mpr (by linarith)⟩
  apply (mul_le_mul h₁ (Real.exp_le_exp.mpr h₂) (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq
  rw [← Real.exp_add]
  congr 1
  ring

end GsqgSingular.GlobalEnergy
