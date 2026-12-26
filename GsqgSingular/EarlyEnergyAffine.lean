/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyOperator

@[expose] public section

/-!
# Exact cancellation for horizontal dilation and cost of shear

For each differentiated affine factor the remaining jet has one
horizontal letter added. Removing a horizontal letter gives the exact
diagonal. Removing a vertical one gains h/p ≤ 1/N.
-/

noncomputable section
open MeasureTheory Set
open scoped Real ContDiff
namespace GsqgSingular.EarlyEnergy
open GlobalEnergy (Word step axis jet canonical jet_snoc)

variable {w r : Word} {m : ℕ} {X Y B D : ℝ} {g : Field} {q : Field → ℝ}

def affine (X Y : ℝ) : Field := fun z => X*z.1 + Y*z.2

theorem affine_reg (X Y : ℝ) (n : ℕ) : ContDiff ℝ n (affine X Y) :=
  (contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)

theorem affine_step (X Y : ℝ) (i : Bool) :
    step 1 i (affine X Y) = fun _ => if i then Y else X := by
  funext x
  have h := (((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).const_mul X).add
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).const_mul Y)).fderiv
  rw [GlobalEnergy.step_apply, one_mul]
  change fderiv ℝ ((fun z : Point => X*z.1) + fun z : Point => Y*z.2) x (axis i) = _
  rw [h]
  change X*(axis i).1 + Y*(axis i).2 = _
  cases i <;> simp [axis]

theorem canonical_counted (w : Word) :
    canonical w = List.replicate (w.count false) false ++ List.replicate (w.count true) true := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    cases i
    · simp [canonical, ih, List.replicate_succ]
    · simp only [canonical, ih, List.count_cons_self]
      rw [List.replicate_add, List.append_assoc]
      simp

theorem Split.last (w : Word) (i : Bool) : Split (w++[i]) [i] w := by
  refine ⟨by simp [add_comm],fun b => by simp [add_comm],?_,by simp⟩
  intro hw
  simp [hw]

theorem Split.diagonal (h : Split w [false] r) :
    canonical (false::r) = canonical w := by
  have hf := h.count false
  have ht := h.count true
  simp only [List.count_cons_self, List.count_nil, List.count_cons_of_ne (by decide : false ≠ true)]
    at hf ht
  rw [canonical_counted, canonical_counted]
  simp [← hf, ← ht, add_comm]

theorem affine_bound (hq : AdditiveOnContinuous q)
    (hg : ContDiff ℝ w.length g) (hB : 0 ≤ B)
    (hx : ∀ r : Word, Split w [false] r → q (X • jet 1 r g) = D)
    (hy : ∀ r : Word, Split w [true] r → |q (Y • jet 1 r g)| ≤ B) :
    |q (jet 1 w (affine X Y * g)) - q (affine X Y * jet 1 w g) -
        (w.count false:ℝ)*D| ≤ (w.length:ℝ) * B := by
  induction w using List.reverseRecOn generalizing g with
  | nil => simp [jet]
  | append_singleton w i ih =>
    simp only [List.length_append, List.length_singleton] at hg
    have hg' := step_reg hg i
    have hq' := ih hg' (fun r h => by rw [← jet_snoc]; exact hx _ (h.second i))
      (fun r h => by rw [← jet_snoc]; exact hy _ (h.second i))
    let A := if i then Y else X
    have ha := affine_reg X Y w.length
    have ha' : Differentiable ℝ (affine X Y) := (affine_reg X Y 1).differentiable (by simp)
    have hg₀ : ContDiff ℝ w.length g := hg.of_le (by simp)
    have hAg : ContDiff ℝ w.length (A • g) := contDiff_const.mul hg₀
    have hstep : step 1 i (affine X Y * g) = A • g + affine X Y * step 1 i g := by
      rw [step_mul ha' (hg.differentiable (by simp)), affine_step]
      rfl
    rw [jet_snoc, hstep, jet_add (w := w) hAg (mul_reg ha hg') le_rfl,
      hq (jet_cont (w := w) hAg le_rfl) (jet_cont (w := w) (mul_reg ha hg') le_rfl),
      jet_smul (w := w) hg₀ le_rfl, jet_snoc, List.count_append,
      List.length_append, List.length_singleton]
    cases i
    · have hh := hx _ (Split.last w false)
      simp only [A, Bool.false_eq_true, ↓reduceIte, hh, Nat.cast_add, Nat.cast_one,
        List.count_cons_self, List.count_nil, zero_add]
      rw [show D + q (jet 1 w (affine X Y * step 1 false g)) -
          q (affine X Y * jet 1 w (step 1 false g)) - ((w.count false:ℝ)+1)*D =
        q (jet 1 w (affine X Y * step 1 false g)) -
          q (affine X Y * jet 1 w (step 1 false g)) - (w.count false:ℝ)*D by ring]
      exact hq'.trans (mul_le_mul_of_nonneg_right (by linarith) hB)
    · have hh := hy _ (Split.last w true)
      simp [A]
      rw [show q (Y • jet 1 w g) + q (jet 1 w (affine X Y * step 1 true g)) -
          q (affine X Y * jet 1 w (step 1 true g)) - (w.count false:ℝ)*D =
        q (Y • jet 1 w g) + (q (jet 1 w (affine X Y * step 1 true g)) -
          q (affine X Y * jet 1 w (step 1 true g)) - (w.count false:ℝ)*D) by ring]
      exact ((abs_add_le _ _).trans (add_le_add hh hq')).trans_eq (by ring)


theorem Split.length_singleton {i : Bool} (h : Split w [i] r) : (false::r).length = w.length := by
  simpa only [List.length_cons, List.length_nil, zero_add, add_comm] using h.length

namespace Slice
variable (s : Slice)

theorem test_near (hw : w.length ≤ s.m) {f : Field} (hf : Test f) :
    |s.test w f| ≤ s.E * (s.W w * norm₂ (s.Ω*f)) := by
  have hh := s.triple_bound hw (a := (1 : Field)) continuous_const hf zero_le_one
    (fun x => by simp)
  simpa only [one_mul, mul_one] using hh

theorem shear_weight (h : Split w [true] r) :
    s.N * s.W w ≤ s.W (false::r) := by
  unfold W
  rw [split_weight h, wt_cons, ← mul_assoc]
  have hF : factor s.p s.h [true] = s.h := by simp [factor]
  rw [hF]
  exact mul_le_mul_of_nonneg_right s.scale.low (s.Wpos r).le

theorem shear_test (hw : w.length ≤ s.m) (h : Split w [true] r) (Y : ℝ) :
    |s.test w (Y • s.U (false::r))| ≤ (|Y|/s.N) * s.E^2 := by
  have hr : (false::r).length ≤ s.m := h.length_singleton.trans_le hw
  have hN := zero_lt_one.trans_le s.scale.one
  rw [test_smul, abs_mul]
  refine (mul_le_mul_of_nonneg_left (s.test_near hw (s.testU hr)) (abs_nonneg _)).trans ?_
  have hh := (mul_le_mul_of_nonneg_right (s.shear_weight h)
    (norm₂_nonneg (s.Ω * s.U (false::r)))).trans (s.L2 hr)
  rw [mul_assoc] at hh
  have he := mul_le_mul_of_nonneg_left ((le_div_iff₀' hN).mpr hh)
    (mul_nonneg (abs_nonneg Y) s.E₀)
  rw [← mul_assoc]
  exact he.trans_eq (by ring)

/-- The coefficient X is 2χ. It cancels the horizontal part of
the weight derivative once the volume term is added. -/
theorem affine_test (hw : w.length ≤ s.m) (X Y : ℝ) :
    |s.test w (jet 1 w (affine X Y * step 1 false s.u)) -
      s.test w (affine X Y * step 1 false (s.U w)) -
        (w.count false:ℝ) * (X * s.test w (s.U w))| ≤
      (s.m:ℝ) * (|Y|/s.N * s.E^2) := by
  have hN := zero_lt_one.trans_le s.scale.one
  have hB : 0 ≤ |Y|/s.N * s.E^2 := by positivity
  have h₀ : AdditiveOnContinuous (s.test w) := s.test_add hw
  have hg := jet_lower (step_reg s.regular false) hw
  rw [U, ← jet_comm s.regular (w := w) (by omega)]
  refine le_trans (affine_bound h₀ hg hB ?_ ?_)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hw) hB)
  · intro r h
    have hr := h.length_singleton.trans_le hw
    rw [test_smul, jet_comm s.regular (w := r) (by simp at hr; omega)]
    change X * s.test w (jet 1 (false::r) s.u) = X * s.test w (jet 1 w s.u)
    rw [← jet_canonical s.regular (w := false::r) (by omega),
      ← jet_canonical s.regular (w := w) (by omega), h.diagonal]
  · intro r h
    have hr := h.right_le.trans hw
    rw [jet_comm s.regular (w := r) (by omega)]
    exact s.shear_test hw h Y

end Slice

end GsqgSingular.EarlyEnergy
