/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.GlobalEnergyLeibniz

@[expose] public section

/-!
# Bounds for all differentiated terms

There are four contributions. The first uses only the exterior
derivative bound on the error support. The second is the model's
velocity in the transport commutator. The other two have the most
singular multiplier acting on the error. Their terms of order six
use the diagonal estimate and never differentiate the error seven
times in a norm.
-/

noncomputable section
open MeasureTheory Set
open scoped Real ContDiff
namespace GsqgSingular.GlobalEnergy
open LocalComparison

variable {δ C A H B : ℝ} {e G v : Field} {w : Word} {D : Field → Field}

def comm (δ : ℝ) (w : Word) (i : Bool) (v e : Field) : ℝ :=
  pair (jet δ w e) (jet δ w (v * step δ i e)) -
    pair (jet δ w e) (v * jet δ w (step δ i e))

theorem SupBound.point (h : SupBound δ 4 e A) (i : Bool) (x : Point) :
    |step δ i e x| ≤ A := h [i] (by simp) x

theorem SupBound.step_point (h : SupBound δ 4 e A) (i j : Bool) (x : Point) :
    |step δ j (step δ i e) x| ≤ A := h [j,i] (by simp) x

theorem SupBound.op (hD : Operator δ C D) (he : SmoothPeriodic e) {n : ℕ}
    (h : SupBound δ n e A) (hA : 0 ≤ A) (hw : w.length + 1 ≤ n) (x : Point) :
    |jet δ w (D e) x| ≤ C * A := by
  rw [hD.jet_eq he]
  exact hD.bounded (jet_reg he _ _) hA (h w (by omega))
    (fun i => h (i :: w) hw) x

theorem op_l2 (hδ : 0 < δ) (hD : Operator δ C D) (he : SmoothPeriodic e)
    (hw : w.length ≤ 5) :
    l2 (jet δ w (D e)) ≤ C * (δ * size δ e) := by
  rw [hD.jet_eq he]
  exact hD.square (jet_reg he _ _) (mul_nonneg hδ.le (size_nonneg _ _))
    (l2_jet_le hδ he (by omega)) (fun i =>
      l2_jet_le (w := i :: w) hδ he (by simp only [List.length_cons]; omega))

private theorem product_of_bounds {a b f : Field} {M : ℝ}
    (hf : SmoothPeriodic f) (ha : SmoothPeriodic a) (hb : SmoothPeriodic b)
    (hA : 0 ≤ A) (h : ∀ x, f x ≠ 0 → |a x| ≤ A) (h₁ : l2 f ≤ M) (h₂ : l2 b ≤ M) :
    |pair f (a * b)| ≤ A * M ^ 2 := by
  have hM := (l2_nonneg f).trans h₁
  apply (triple_le hf ha hb hA h).trans
  rw [sq, ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left h₁ hA) h₂ (l2_nonneg b) (mul_nonneg hA hM)

private theorem product_of_square {a b f : Field} {M : ℝ}
    (hf : SmoothPeriodic f) (ha : SmoothPeriodic a) (hb : SmoothPeriodic b)
    (hA : 0 ≤ A) (h : ∀ x, |b x| ≤ A)
    (h₁ : l2 f ≤ M) (h₂ : l2 a ≤ C * M) :
    |pair f (a * b)| ≤ C * A * M ^ 2 := by
  rw [mul_comm a b]
  apply (triple_le hf hb ha hA (fun x _ => h x)).trans
  have hM := (l2_nonneg f).trans h₁
  apply (mul_le_mul (mul_le_mul_of_nonneg_left h₁ hA) h₂ (l2_nonneg a)
    (mul_nonneg hA hM)).trans_eq
  ring

theorem exterior_comm (hδ : 0 < δ) (he : SmoothPeriodic e) (hv : SmoothPeriodic v)
    (hH : 0 ≤ H) (hm : Margin δ v e H) (hw : w.length ≤ 6) (i : Bool) :
    |comm δ w i v e| ≤ 2 ^ w.length * (H * (δ * size δ e) ^ 2) := by
  refine commutator_le (jet_reg he _ _) hv (step_reg he _ _) (mul_nonneg hH (sq_nonneg _)) ?_
  intro l r hl hn _
  have hp : 0 < l.length := List.length_pos_iff.mpr hn
  rw [← jet_snoc]
  exact product_of_bounds (jet_reg he _ _) (jet_reg hv _ _) (jet_reg he _ _)
    hH (fun x hx => hm l hn (by omega) x (jet_supported hx))
    (l2_jet_le hδ he hw) (l2_jet_le hδ he (by simp only [List.length_append, List.length_singleton]; omega))


theorem model_comm (hδ : 0 < δ) (hC : 0 ≤ C) (hB : 0 ≤ B) (hD : Operator δ C D)
    (he : SmoothPeriodic e) (hG : SmoothPeriodic G) (hb : SupBound δ 7 G B)
    (hw : w.length ≤ 6) (i : Bool) :
    |comm δ w i (D G) e| ≤ 2 ^ w.length * (C * B * (δ * size δ e) ^ 2) := by
  refine commutator_le (jet_reg he _ _) (hD.reg hG) (step_reg he _ _) (by positivity) ?_
  intro l r hl hn _
  have hp : 0 < l.length := List.length_pos_iff.mpr hn
  rw [← jet_snoc]
  exact product_of_bounds (jet_reg he _ _) (jet_reg (hD.reg hG) _ _) (jet_reg he _ _)
    (mul_nonneg hC hB) (fun x _ => hb.op hD hG hB (by omega) x)
    (l2_jet_le hδ he hw) (l2_jet_le hδ he (by simp only [List.length_append, List.length_singleton]; omega))

private theorem diagonal_le (hδ : 0 < δ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hD : Operator δ C D) (he : SmoothPeriodic e) (hG : SmoothPeriodic G)
    {n : ℕ} (hb : SupBound δ n G B) (hn : 2 ≤ n) (hw : w.length ≤ 6) (i : Bool) :
    |pair (jet δ w e) (jet δ w (D e) * step δ i G)| ≤ C * B * (δ * size δ e) ^ 2 := by
  rw [hD.jet_eq he]
  apply (hD.diagonal (jet_reg he _ _) (step_reg hG _ _) hB
    (hb [i] (by simp; omega)) (fun j => hb [j,i] hn)).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC hB)
  rw [← l2_sq]
  exact pow_le_pow_left₀ (l2_nonneg _) (l2_jet_le hδ he hw) 2

theorem self_comm (hδ : 0 < δ) (hC : 0 ≤ C) (hA : 0 ≤ A) (hD : Operator δ C D)
    (he : SmoothPeriodic e) (ha : SupBound δ 4 e A) (hw : w.length ≤ 6) (i : Bool) :
    |comm δ w i (D e) e| ≤ 2 ^ w.length * (C * A * (δ * size δ e) ^ 2) := by
  refine commutator_le (jet_reg he _ _) (hD.reg he) (step_reg he _ _) (by positivity) ?_
  intro l r hl hn hr
  by_cases hz : r = []
  · rw [hr hz, hz, jet]
    exact diagonal_le hδ hC hA hD he he ha (by decide) hw i
  have hp := List.length_pos_iff.mpr hn
  have hp' := List.length_pos_iff.mpr hz
  rw [← jet_snoc]
  by_cases hk : l.length ≤ 3
  · exact product_of_bounds (jet_reg he _ _) (jet_reg (hD.reg he) _ _) (jet_reg he _ _)
      (mul_nonneg hC hA) (fun x _ => ha.op hD he hA (by omega) x)
      (l2_jet_le hδ he hw) (l2_jet_le hδ he (by simp only [List.length_append, List.length_singleton]; omega))
  exact product_of_square (jet_reg he _ _) (jet_reg (hD.reg he) _ _) (jet_reg he _ _) hA
    (ha _ (by simp only [List.length_append, List.length_singleton]; omega))
    (l2_jet_le hδ he hw) (op_l2 hδ hD he (by omega))

theorem coupling_le (hδ : 0 < δ) (hC : 0 ≤ C) (hB : 0 ≤ B) (hD : Operator δ C D)
    (he : SmoothPeriodic e) (hG : SmoothPeriodic G) (hb : SupBound δ 7 G B)
    (hw : w.length ≤ 6) (i : Bool) :
    |pair (jet δ w e) (jet δ w (D e * step δ i G))| ≤
      2 ^ w.length * (C * B * (δ * size δ e) ^ 2) := by
  refine product_le (jet_reg he _ _) (hD.reg he) (step_reg hG _ _) ?_
  intro l r hl hr
  by_cases hz : r = []
  · rw [hr hz, hz, jet]
    exact diagonal_le hδ hC hB hD he hG hb (by decide) hw i
  have hp := List.length_pos_iff.mpr hz
  rw [← jet_snoc]
  exact product_of_square (jet_reg he _ _) (jet_reg (hD.reg he) _ _) (jet_reg hG _ _) hB
    (hb _ (by simp only [List.length_append, List.length_singleton]; omega))
    (l2_jet_le hδ he hw) (op_l2 hδ hD he (by omega))

end GsqgSingular.GlobalEnergy
