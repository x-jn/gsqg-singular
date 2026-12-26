/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyJets
public import GsqgSingular.EarlyEnergyKernel

@[expose] public section

/-!
# Product estimates for a continuous input

Following the ordered recurrence for the global energy, keep track of
both multiplicities. The probe may be point evaluation or a weighted
pairing with a compactly supported jet. Additivity is needed only on
continuous inputs, so it never asserts linearity of a divergent integral.
-/

noncomputable section
open MeasureTheory Set
open scoped Real ContDiff
namespace GsqgSingular.EarlyEnergy
open GlobalEnergy (Word step jet jet_snoc)

def AdditiveOnContinuous (q : Field → ℝ) : Prop :=
  ∀ ⦃a b : Field⦄, Continuous a → Continuous b → q (a+b) = q a + q b

variable {q : Field → ℝ} {Ω a b f g : Field} {A : ℝ} {w : Word} {m : ℕ}

theorem probe_eval (x : Point) : AdditiveOnContinuous (fun v => v x) :=
  by
    intro a b ha hb
    rfl

theorem probe_pair (hΩ : Continuous Ω) (hf : Test f) :
    AdditiveOnContinuous (wpair Ω f) := by
  intro a b ha hb
  unfold wpair
  rw [mul_add, pair_add (hf.left hΩ) (hΩ.mul ha) (hΩ.mul hb)]

theorem AdditiveOnContinuous.mul (hq : AdditiveOnContinuous q) (hg : Continuous g) :
    AdditiveOnContinuous (fun v => q (v*g)) := by
  intro a b ha hb
  change q ((a+b)*g) = q (a*g) + q (b*g)
  rw [add_mul]
  exact hq (ha.mul hg) (hb.mul hg)

theorem AdditiveOnContinuous.smul (hq : AdditiveOnContinuous q) (c : ℝ) :
    AdditiveOnContinuous (fun v => c * q v) := by
  intro a b ha hb
  change c * q (a+b) = c * q a + c * q b
  rw [hq ha hb, mul_add]

theorem mul_reg (hf : ContDiff ℝ m f) (hg : ContDiff ℝ m g) :
    ContDiff ℝ m (f*g) := hf.mul hg

theorem mul_cont (hf : Continuous f) (hg : Continuous g) : Continuous (f*g) := hf.mul hg

theorem add_reg (hf : ContDiff ℝ m f) (hg : ContDiff ℝ m g) :
    ContDiff ℝ m (f+g) := hf.add hg

theorem add_cont (hf : Continuous f) (hg : Continuous g) : Continuous (f+g) := hf.add hg

theorem smul_reg (hf : ContDiff ℝ m f) (z : ℝ) :
    ContDiff ℝ m (z • f) := contDiff_const.mul hf

theorem jet_lower (hf : ContDiff ℝ m f) (hw : w.length ≤ m) :
    ContDiff ℝ w.length f := hf.of_le (by exact_mod_cast hw)

private theorem split_aux (hq : AdditiveOnContinuous q)
    (ha : ContDiff ℝ w.length a) (hb : ContDiff ℝ w.length b)
    (h : ∀ l r : Word, Split w l r → |q (jet 1 l a * jet 1 r b)| ≤ A) :
    |q (jet 1 w (a*b))| ≤ 2 ^ w.length * A := by
  induction w using List.reverseRecOn generalizing a b with
  | nil => simpa only [jet, List.length_nil, pow_zero, one_mul] using h [] [] Split.empty
  | append_singleton w i ih =>
    simp only [List.length_append, List.length_singleton] at ha hb
    have ha' := step_reg ha i
    have hb' := step_reg hb i
    have ha₀ : ContDiff ℝ w.length a := ha.of_le (by simp)
    have hb₀ : ContDiff ℝ w.length b := hb.of_le (by simp)
    have h₁ := ih ha' hb₀ (by
      intro l r hl
      rw [← jet_snoc]
      exact h _ _ (hl.first i))
    have h₂ := ih ha₀ hb' (by
      intro l r hl
      rw [← jet_snoc]
      exact h _ _ (hl.second i))
    have hu := mul_reg ha' hb₀
    have hv := mul_reg ha₀ hb'
    rw [jet_snoc, step_mul (ha.differentiable (by simp)) (hb.differentiable (by simp)),
      jet_add (w := w) hu hv le_rfl, hq (jet_cont (w := w) hu le_rfl) (jet_cont (w := w) hv le_rfl)]
    refine ((abs_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq ?_
    rw [List.length_append, List.length_singleton, pow_succ]
    ring

theorem split_bound (hq : AdditiveOnContinuous q) (ha : ContDiff ℝ m a)
    (hb : ContDiff ℝ m b) (hw : w.length ≤ m)
    (h : ∀ l r : Word, Split w l r → |q (jet 1 l a * jet 1 r b)| ≤ A) :
    |q (jet 1 w (a*b))| ≤ 2 ^ w.length * A :=
  split_aux hq (jet_lower ha hw) (jet_lower hb hw) h

private theorem commutator_aux (hq : AdditiveOnContinuous q)
    (ha : ContDiff ℝ w.length a) (hb : ContDiff ℝ w.length b) (hA : 0 ≤ A)
    (h : ∀ l r : Word, Split w l r → l ≠ [] → |q (jet 1 l a * jet 1 r b)| ≤ A) :
    |q (jet 1 w (a*b)) - q (a * jet 1 w b)| ≤ 2 ^ w.length * A := by
  induction w using List.reverseRecOn generalizing a b with
  | nil => simpa [jet] using hA
  | append_singleton w i ih =>
    simp only [List.length_append, List.length_singleton] at ha hb
    have ha' := step_reg ha i
    have hb' := step_reg hb i
    have ha₀ : ContDiff ℝ w.length a := ha.of_le (by simp)
    have hb₀ : ContDiff ℝ w.length b := hb.of_le (by simp)
    have h₁ := split_aux (w := w) (A := A) hq ha' hb₀ (by
      intro l r hl
      rw [← jet_snoc]
      exact h _ _ (hl.first i) (by simp))
    have h₂ := ih ha₀ hb' (by
      intro l r hl hn
      rw [← jet_snoc]
      exact h _ _ (hl.second i) hn)
    have hu := mul_reg ha' hb₀
    have hv := mul_reg ha₀ hb'
    rw [jet_snoc, step_mul (ha.differentiable (by simp)) (hb.differentiable (by simp)),
      jet_add (w := w) hu hv le_rfl, hq (jet_cont (w := w) hu le_rfl) (jet_cont (w := w) hv le_rfl),
      jet_snoc, add_sub_assoc]
    refine ((abs_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq ?_
    rw [List.length_append, List.length_singleton, pow_succ]
    ring

theorem commutator_bound (hq : AdditiveOnContinuous q) (ha : ContDiff ℝ m a)
    (hb : ContDiff ℝ m b) (hw : w.length ≤ m) (hA : 0 ≤ A)
    (h : ∀ l r : Word, Split w l r → l ≠ [] → |q (jet 1 l a * jet 1 r b)| ≤ A) :
    |q (jet 1 w (a*b)) - q (a * jet 1 w b)| ≤ 2 ^ w.length * A :=
  commutator_aux hq (jet_lower ha hw) (jet_lower hb hw) hA h

end GsqgSingular.EarlyEnergy
