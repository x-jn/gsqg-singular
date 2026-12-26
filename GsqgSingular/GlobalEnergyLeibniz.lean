/- Jianuo Xu, CC BY 4.0. -/
module
public import GsqgSingular.GlobalEnergyDefs

@[expose] public section

/-!
# Leibniz estimates with the two extreme terms identified

Splitting an ordered word of coordinate derivatives recursively preserves
the order of the word when all derivatives hit the first factor. This
allows a diagonal skew estimate at the top order. For a transport
commutator, the term with no derivatives on the velocity is absent.
-/

noncomputable section
open MeasureTheory Set
open scoped Real ContDiff
namespace GsqgSingular.GlobalEnergy
open LocalComparison

variable {δ A C : ℝ} {a b f : Field} {w : Word}

theorem multiply_le (hf : SmoothPeriodic f) (ha : SmoothPeriodic a) (hA : 0 ≤ A)
    (h : ∀ x, f x ≠ 0 → |a x| ≤ A) :
    l2 (f * a) ≤ A * l2 f := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg hA (l2_nonneg _), ?_⟩
  rw [mul_pow, l2_sq]
  unfold mass
  rw [← integral_const_mul]
  refine setIntegral_mono_on
    (((mul_reg hf ha).1.continuous.pow 2).continuousOn.integrableOn_compact Gradient.cell_compact)
    ((continuous_const.mul (hf.1.continuous.pow 2)).continuousOn.integrableOn_compact
      Gradient.cell_compact) measurableSet_Icc ?_
  intro x _
  by_cases hz : f x = 0
  · simp [hz]
  rw [Pi.mul_apply, mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((h x hz).trans (le_abs_self A))) (sq_nonneg _)

/-- The bounded factor only needs control where the test is nonzero. -/
theorem triple_le (hf : SmoothPeriodic f) (ha : SmoothPeriodic a) (hb : SmoothPeriodic b)
    (hA : 0 ≤ A) (h : ∀ x, f x ≠ 0 → |a x| ≤ A) :
    |pair f (a * b)| ≤ A * l2 f * l2 b := by
  rw [show pair f (a * b) = pair (f * a) b from by simp only [pair, Pi.mul_apply, mul_assoc]]
  exact (pair_le (mul_reg hf ha) hb).trans
    (mul_le_mul_of_nonneg_right (multiply_le hf ha hA h) (l2_nonneg _))

theorem product_le (hf : SmoothPeriodic f) (ha : SmoothPeriodic a) (hb : SmoothPeriodic b)
    (h : ∀ l r : Word, l.length + r.length = w.length →
      (r = [] → l = w) → |pair f (jet δ l a * jet δ r b)| ≤ C) :
    |pair f (jet δ w (a * b))| ≤ 2 ^ w.length * C := by
  induction w using List.reverseRecOn generalizing a b with
  | nil => simpa only [jet, List.length_nil, pow_zero, one_mul] using h [] [] rfl (fun _ => rfl)
  | append_singleton w i ih =>
    have ha' := step_reg ha δ i
    have hb' := step_reg hb δ i
    have h₁ := ih ha' hb (by
      intro l r hl hr
      rw [← jet_snoc]
      apply h
      · simp only [List.length_append, List.length_singleton]
        omega
      · intro hnil
        rw [hr hnil])
    have h₂ := ih ha hb' (by
      intro l r hl _
      rw [← jet_snoc]
      apply h
      · simp only [List.length_append, List.length_singleton]
        omega
      · simp)
    have hu := mul_reg ha' hb
    have hv := mul_reg ha hb'
    rw [jet_snoc, step_mul ha hb, jet_add hu hv, pair_add hf (jet_reg hu _ _) (jet_reg hv _ _)]
    apply ((abs_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq
    rw [List.length_append, List.length_singleton, pow_succ]
    ring

theorem commutator_le (hf : SmoothPeriodic f) (ha : SmoothPeriodic a) (hb : SmoothPeriodic b)
    (hC : 0 ≤ C)
    (h : ∀ l r : Word, l.length + r.length = w.length → l ≠ [] →
      (r = [] → l = w) → |pair f (jet δ l a * jet δ r b)| ≤ C) :
    |pair f (jet δ w (a * b)) - pair f (a * jet δ w b)| ≤ 2 ^ w.length * C := by
  induction w using List.reverseRecOn generalizing a b with
  | nil => simpa [jet] using hC
  | append_singleton w i ih =>
    have ha' := step_reg ha δ i
    have hb' := step_reg hb δ i
    have h₁ := product_le (w := w) (δ := δ) (C := C) hf ha' hb (by
      intro l r hl hr
      rw [← jet_snoc]
      apply h
      · simp only [List.length_append, List.length_singleton]
        omega
      · simp
      · intro hnil
        rw [hr hnil])
    have h₂ := ih ha hb' (by
      intro l r hl hn _
      rw [← jet_snoc]
      apply h
      · simp only [List.length_append, List.length_singleton]
        omega
      · exact hn
      · simp)
    have hu := mul_reg ha' hb
    have hv := mul_reg ha hb'
    rw [jet_snoc, step_mul ha hb, jet_add hu hv, pair_add hf (jet_reg hu _ _) (jet_reg hv _ _),
      jet_snoc, add_sub_assoc]
    apply ((abs_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq
    rw [List.length_append, List.length_singleton, pow_succ]
    ring

end GsqgSingular.GlobalEnergy
