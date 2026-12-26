/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyPlane

@[expose] public section

/-!
# Finite differentiability on the whole plane

Use the same ordered words of coordinate directions as the physical
comparison. No periodicity or smoothness beyond the stated order is
needed here.
-/

noncomputable section
open MeasureTheory Set
open scoped Real ContDiff
namespace GsqgSingular.EarlyEnergy
open GlobalEnergy (Word axis step jet words indices canonical jet_snoc jet_append)

variable {f g : Field} {m n : ℕ} {w : Word}

theorem step_reg (hf : ContDiff ℝ (n+1 : ℕ) f) (i : Bool) :
    ContDiff ℝ n (step 1 i f) :=
  (hf.fderiv_right (m := n) (by simp)).clm_apply contDiff_const

theorem jet_reg (hf : ContDiff ℝ n f) (hw : m + w.length ≤ n) :
    ContDiff ℝ m (jet 1 w f) := by
  induction w generalizing m with
  | nil =>
    simp only [List.length_nil, add_zero] at hw
    exact hf.of_le (by exact_mod_cast hw)
  | cons i w ih =>
    simp only [List.length_cons] at hw
    exact step_reg (ih (m := m+1) (by omega)) i

theorem jet_cont (hf : ContDiff ℝ n f) (hw : w.length ≤ n) :
    Continuous (jet 1 w f) := (jet_reg hf (m := 0) (w := w) (by simpa using hw)).continuous

theorem jet_diff (hf : ContDiff ℝ n f) (hw : w.length < n) :
    Differentiable ℝ (jet 1 w f) :=
  (jet_reg hf (m := 1) (w := w) (by omega)).differentiable (by norm_num)

theorem jet_compact (hf : HasCompactSupport f) (w : Word) :
    HasCompactSupport (jet 1 w f) := by
  induction w with
  | nil => exact hf
  | cons i w ih => exact ih.fderiv_apply ℝ _

theorem jet_test (hf : ContDiff ℝ n f) (hs : HasCompactSupport f) (hw : w.length ≤ n) :
    Test (jet 1 w f) := ⟨jet_cont hf hw, jet_compact hs w⟩

theorem step_mul (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : Bool) :
    step 1 i (f*g) = step 1 i f * g + f * step 1 i g := by
  funext x
  unfold step
  rw [fderiv_mul (hf x) (hg x)]
  change f x * fderiv ℝ g x _ + g x * fderiv ℝ f x _ =
    fderiv ℝ f x _ * g x + f x * fderiv ℝ g x _
  ring

theorem step_comm (hf : ContDiff ℝ 2 f) (i j : Bool) :
    step 1 i (step 1 j f) = step 1 j (step 1 i f) := by
  funext x
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have he (b : Bool) (v : Point) :
      fderiv ℝ (step 1 b f) x v = fderiv ℝ (fderiv ℝ f) x v ((1:ℝ) • axis b) := by
    unfold step
    rw [fderiv_clm_apply hd (differentiableAt_const (c := (1:ℝ) • axis b))]
    simp
  change fderiv ℝ (step 1 j f) x ((1:ℝ) • axis i) =
    fderiv ℝ (step 1 i f) x ((1:ℝ) • axis j)
  rw [he, he]
  exact hf.contDiffAt.isSymmSndFDerivAt (by norm_num) _ _

theorem jet_comm (hf : ContDiff ℝ n f) (hw : w.length < n) (i : Bool) :
    jet 1 w (step 1 i f) = step 1 i (jet 1 w f) := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    simp only [List.length_cons] at hw
    have h₂ : ContDiff ℝ 2 (jet 1 w f) := by
      simpa using jet_reg hf (m := 2) (w := w) (by omega)
    rw [jet, ih (by omega), jet, step_comm h₂]

theorem jet_canonical (hf : ContDiff ℝ n f) (hw : w.length ≤ n) :
    jet 1 (canonical w) f = jet 1 w f := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [List.length_cons] at hw
    cases i
    · rw [canonical, jet, jet, ih (by omega)]
    · rw [canonical, jet_snoc, jet_comm hf (w := canonical w) (by
        rw [GlobalEnergy.canonical_length]; omega), jet, ih (by omega)]

theorem jet_add (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) (hw : w.length ≤ n) :
    jet 1 w (f+g) = jet 1 w f + jet 1 w g := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [List.length_cons] at hw
    rw [jet, ih (by omega), jet, jet]
    funext x
    unfold step
    rw [fderiv_add (jet_diff hf (w := w) (by omega) x) (jet_diff hg (w := w) (by omega) x)]
    rfl

theorem jet_sub (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) (hw : w.length ≤ n) :
    jet 1 w (f-g) = jet 1 w f - jet 1 w g := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [List.length_cons] at hw
    rw [jet, ih (by omega), jet, jet]
    funext x
    unfold step
    rw [fderiv_sub (jet_diff hf (w := w) (by omega) x) (jet_diff hg (w := w) (by omega) x)]
    rfl

theorem jet_smul (hf : ContDiff ℝ n f) (hw : w.length ≤ n) (c : ℝ) :
    jet 1 w (c • f) = c • jet 1 w f := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [List.length_cons] at hw
    rw [jet, ih (by omega), jet]
    funext x
    unfold step
    rw [fderiv_const_smul (jet_diff hf (w := w) (by omega) x)]
    rfl

/-- Ordered product rules will preserve this split of both counts. -/
structure Split (w l r : Word) : Prop where
  length : l.length + r.length = w.length
  count : ∀ b : Bool, l.count b + r.count b = w.count b
  right_nil : r = [] → l = w
  left_nil : l = [] → r = w

namespace Split

variable {l r : Word}

theorem empty : Split [] [] [] := ⟨rfl, fun b => by simp, fun _ => rfl, fun _ => rfl⟩

theorem first (h : Split w l r) (i : Bool) : Split (w++[i]) (l++[i]) r := by
  refine ⟨?_,fun b => ?_,?_,by simp⟩
  · simp only [List.length_append, List.length_singleton]
    have := h.length
    omega
  · simp only [List.count_append]
    have := h.count b
    omega
  · intro hr
    rw [h.right_nil hr]

theorem second (h : Split w l r) (i : Bool) : Split (w++[i]) l (r++[i]) := by
  refine ⟨?_,fun b => ?_,by simp,?_⟩
  · simp only [List.length_append, List.length_singleton]
    have := h.length
    omega
  · simp only [List.count_append]
    have := h.count b
    omega
  · intro hl
    rw [h.left_nil hl]

theorem left_le (h : Split w l r) : l.length ≤ w.length := by
  have := h.length
  omega

theorem right_le (h : Split w l r) : r.length ≤ w.length := by
  have := h.length
  omega

end Split

end GsqgSingular.EarlyEnergy
