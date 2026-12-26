/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyWeights
public import GsqgSingular.EarlyEnergyLeibniz

@[expose] public section

/-!
# Weighted operator estimates at one early time

The kernel assumptions are the scalar estimates at the three splitting
scales. The last two fields ask for the ordinary convolution product rule
only to the finite order used. In particular no norm of the derivative of
the regularized kernel enters the constants.
-/

noncomputable section
open MeasureTheory Set
open scoped Real ContDiff
namespace GsqgSingular.EarlyEnergy
open GlobalEnergy (Word jet step axis)
open PV.Convolution (Bound modulus envelope)

structure KernelData (k : Field) (m : ℕ) (d h C J : ℝ) : Prop where
  test : Test k
  one : Bound k 1 C
  large : Bound k d C
  small : Bound k h J
  support : ∀ z, k z ≠ 0 → ‖z‖ ≤ d
  commute : ∀ {u : Field}, ContDiff ℝ (m+1 : ℕ) u → HasCompactSupport u →
    ∀ w : Word, w.length ≤ m → jet 1 w (act k u) = act k (jet 1 w u)
  regular : ∀ {u : Field}, ContDiff ℝ (m+1 : ℕ) u → HasCompactSupport u →
    ContDiff ℝ m (act k u)

variable {a f g k : Field} {B C D J : ℝ}

theorem coefficient (ha : Differentiable ℝ a) (h₀ : ∀ x, |a x| ≤ B)
    (h₁ : ∀ i x, |step 1 i a x| ≤ B) : Coefficient a B := by
  have hB := (abs_nonneg _).trans (h₀ 0)
  refine ⟨ha.continuous, hB, h₀, fun x z => ?_⟩
  rcases le_total (PV.radius z / 1) 1 with h|h
  · have hstep : ∀ y, ‖fderiv ℝ a y‖ ≤ 2*B/1 :=
      PV.fderiv_scale zero_lt_one hB
        (fun y => by simpa only [GlobalEnergy.step_apply, axis, one_mul] using h₁ false y)
        (fun y => by simpa only [GlobalEnergy.step_apply, axis, one_mul] using h₁ true y)
    have hh := (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => ha y) (fun y _ => hstep y) (mem_univ (x-z)) (mem_univ x)
    rw [Real.norm_eq_abs, sub_sub_cancel, div_one] at hh
    rw [modulus, min_eq_left h, div_one]
    exact hh.trans (mul_le_mul_of_nonneg_left (PV.norm_le_radius z) (by positivity))
  · rw [modulus, min_eq_right h, mul_one, two_mul]
    exact (abs_sub _ _).trans (add_le_add (h₀ _) (h₀ _))

theorem coefficient_mul (ha : Differentiable ℝ a) (hg : Differentiable ℝ g)
    (h₀ : ∀ x, |a x| ≤ B) (h₁ : ∀ i x, |step 1 i a x| ≤ B)
    (h₂ : ∀ x, |g x| ≤ D) (h₃ : ∀ i x, |step 1 i g x| ≤ D) :
    Coefficient (a*g) (2*(B*D)) := by
  have hB := (abs_nonneg _).trans (h₀ 0)
  have hD := (abs_nonneg _).trans (h₂ 0)
  apply coefficient (ha.mul hg)
  · intro x
    rw [Pi.mul_apply, abs_mul]
    exact (mul_le_mul (h₀ _) (h₂ _) (abs_nonneg _) hB).trans
      (le_mul_of_one_le_left (by positivity) one_le_two)
  intro i x
  rw [step_mul ha hg, Pi.add_apply, Pi.mul_apply, Pi.mul_apply, two_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul (h₁ _ _) (h₂ _) (abs_nonneg _) hB)
    (mul_le_mul (h₀ _) (h₃ _ _) (abs_nonneg _) hB)

theorem act_sup (hk : Test k) (hC : Bound k 1 C) (hf : Coefficient f B) (x : Point) :
    |act k f x| ≤ 2*C*B := by
  have he : act k f x = ∫ z, k z * (f (x-z) - f x) := by
    simp only [mul_sub]
    rw [integral_sub (action_int hk hf.cont x) (hk.integrable.mul_const _),
      integral_mul_const, odd_integral hC.odd, zero_mul, sub_zero]
    rfl
  rw [he, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hC.integrable.mul_const (2*B))
    (Filter.Eventually.of_forall fun z => ?_)).trans ?_
  · rw [Real.norm_eq_abs, abs_mul, abs_sub_comm, envelope]
    exact (mul_le_mul_of_nonneg_left (hf.difference x z) (abs_nonneg _)).trans_eq (by ring)
  rw [integral_mul_const]
  exact (mul_le_mul_of_nonneg_right hC.mass (mul_nonneg zero_le_two hf.nonneg)).trans_eq (by ring)


/-- All hypotheses used at a time slice before imposing the differential
equation. The spatial weight is allowed to grow at infinity. -/
structure Slice where
  m : ℕ
  p : ℝ
  h : ℝ
  P : ℝ
  N : ℝ
  K : ℝ
  A : ℝ
  d : ℝ
  Ω : Field
  u : Field
  order : 6 ≤ m
  scale : Scale p h P N K
  caps : Caps m p h A
  weight : Weight Ω d 2
  weightReg : ContDiff ℝ 1 Ω
  weightStep : ∀ i x, |step 1 i Ω x| ≤ Ω x
  regular : ContDiff ℝ (m+1 : ℕ) u
  compact : HasCompactSupport u

namespace Slice

variable (s : Slice) {w l r : Word}

def E := size s.m s.Ω s.u s.p s.h
def W := wt s.p s.h
def U (w : Word) := jet 1 w s.u
def test (w : Word) (g : Field) := s.W w ^ 2 * wpair s.Ω (s.U w) g

theorem E₀ : 0 ≤ s.E := size_nonneg _ _ _ _ _
theorem Wpos (w : Word) : 0 < s.W w := wt_pos s.scale.p_pos s.scale.pos _
theorem Apos : 0 < s.A := s.caps.pos

theorem testU (hw : w.length ≤ s.m) : Test (s.U w) :=
  jet_test s.regular s.compact (hw.trans (Nat.le_succ _))

theorem regU (hw : w.length ≤ s.m) : ContDiff ℝ 1 (s.U w) := by
  simpa only [Nat.cast_one, U] using jet_reg s.regular (w := w) (m := 1) (by omega)

theorem test_add (hw : w.length ≤ s.m) : AdditiveOnContinuous (s.test w) :=
  (probe_pair s.weight.cont (s.testU hw)).smul _

theorem test_sub (hw : w.length ≤ s.m) (hf : Continuous f) (hg : Continuous g) :
    s.test w (f-g) = s.test w f - s.test w g := by
  simp only [test, wpair, mul_sub, pair_sub ((s.testU hw).left s.weight.cont)
    (s.weight.cont.mul hf) (s.weight.cont.mul hg)]

theorem test_smul (w : Word) (f : Field) (c : ℝ) : s.test w (c • f) = c * s.test w f := by
  simp only [test, wpair, mul_smul_comm, pair_smul]
  ring

theorem test_diag (w : Word) : s.test w (s.U w) = weightedArea s.Ω s.u s.p s.h w := by
  rw [test, wpair, pair_self]
  rfl

theorem L2 (hw : w.length ≤ s.m) : s.W w * norm₂ (s.Ω * s.U w) ≤ s.E :=
  weighted_bound s.regular (Nat.le_succ _) hw

theorem loose (hw : w.length ≤ s.m) : norm₂ (s.Ω * s.U w) ≤ s.A * s.E :=
  weighted_jet s.caps s.regular (Nat.le_succ _) hw

theorem sup (hw : w.length + 2 ≤ s.m) (x : Point) : |s.U w x| ≤ 2 * (s.A * s.E) :=
  jet_sup s.caps s.regular s.compact (Nat.le_succ _) s.weight.cont s.weight.one hw x

theorem coef (hw : w.length + 3 ≤ s.m) : Coefficient (s.U w) (2*(s.A*s.E)) :=
  coefficient ((s.regU (w := w) (by omega)).differentiable one_ne_zero)
    (s.sup (w := w) (by omega))
    (fun i => s.sup (w := i::w) (by simp; omega))

theorem diag_le (hw : w.length ≤ s.m) : weightedArea s.Ω s.u s.p s.h w ≤ s.E^2 := by
  have h := pow_le_pow_left₀ (mul_nonneg (s.Wpos w).le (norm₂_nonneg _)) (s.L2 hw) 2
  rwa [mul_pow, norm₂_sq] at h

theorem triple_bound (hw : w.length ≤ s.m) (ha : Continuous a)
    (hf : Test f) (hB : 0 ≤ B) (hb : ∀ x, |a x| ≤ B) :
    |s.test w (a*f)| ≤ s.E * B * (s.W w * norm₂ (s.Ω*f)) := by
  have hΩ := s.weight.cont
  have hh : wpair s.Ω (s.U w) (a*f) =
      pair (s.Ω * s.U w) (a * (s.Ω*f)) := by rw [wpair, mul_left_comm]
  rw [test, abs_mul, abs_of_nonneg (sq_nonneg _), hh]
  have hu := (pair_abs_le ((s.testU hw).left hΩ) ((hf.left hΩ).left ha)).trans
    (mul_le_mul_of_nonneg_left
      (norm₂_product (hf.left hΩ) ha hB (fun x _ => hb x)) (norm₂_nonneg _))
  refine (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans ?_
  have he := mul_le_mul_of_nonneg_right (s.L2 hw) (mul_nonneg hB
    (mul_nonneg (s.Wpos w).le (norm₂_nonneg (s.Ω*f))))
  rw [mul_assoc s.E]
  exact le_trans (le_of_eq (by ring)) he

theorem top (hw : w.length ≤ s.m) (hk : KernelData k s.m s.d s.h C J)
    (ha : Coefficient a B) :
    |s.test w (a * act k (s.U w))| ≤ 3*C*B*s.E^2 := by
  rw [test, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hC := hk.one.nonneg zero_lt_one
  have hh := weighted_top hk.test hk.one hk.large hk.support s.weight (s.testU hw) ha
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans ?_
  have ht := mul_le_mul_of_nonneg_left (s.diag_le hw)
    (mul_nonneg (by positivity : 0 ≤ 3*C) ha.nonneg)
  unfold weightedArea at ht
  exact le_trans (le_of_eq (by unfold W U; ring)) ht


theorem weighted_step (hw : w.length < s.m) (i : Bool) :
    s.W w * (s.h * norm₂ (step 1 i (s.Ω * s.U w))) ≤ 2*s.E := by
  have hw' : (i::w).length ≤ s.m := hw
  have htest := s.testU hw.le
  have hΩ := s.weight.cont
  have h₂ : Test (step 1 i s.Ω * s.U w) :=
    htest.left ((s.weightReg.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have h₃ := (s.testU hw').left hΩ
  have hw₀ := s.Wpos w
  have hh₀ := s.scale.pos
  have hnorm : norm₂ (step 1 i s.Ω * s.U w) ≤ norm₂ (s.Ω * s.U w) := by
    refine norm₂_mono h₂ (htest.left hΩ) ?_
    intro x
    rw [Pi.mul_apply, Pi.mul_apply, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right ((s.weightStep i x).trans (le_abs_self _)) (abs_nonneg _)
  have hsmall : s.W w * (s.h * norm₂ (s.Ω * s.U w)) ≤ s.E :=
    (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm₂_nonneg _) s.scale.small) hw₀.le).trans (s.L2 hw.le)
  have hlarge : s.W w * (s.h * norm₂ (s.Ω * s.U (i::w))) ≤ s.E := by
    rw [← mul_assoc, mul_comm (s.W w)]
    refine le_trans ?_ (s.L2 hw')
    unfold W
    rw [wt_cons]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (s.scale.letter_lower i) hw₀.le)
      (norm₂_nonneg _)
  rw [step_mul (s.weightReg.differentiable one_ne_zero)
    ((s.regU hw.le).differentiable one_ne_zero)]
  have hnorm' := (norm₂_add_le h₂ h₃).trans (add_le_add hnorm le_rfl)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm' hh₀.le) hw₀.le).trans ?_
  rw [mul_add, mul_add, two_mul]
  exact add_le_add hsmall hlarge


theorem lower (hw : w.length < s.m) (hk : KernelData k s.m s.d s.h C J) :
    s.W w * norm₂ (s.Ω * act k (s.U w)) ≤ (4*(C+J)) * s.E := by
  have hE := s.E₀
  have hW := s.Wpos w
  have h₀ : norm₂ (s.Ω * s.U w) ≤ 2*s.E/s.W w :=
    (le_div_iff₀' hW).mpr ((s.L2 hw.le).trans (le_mul_of_one_le_left hE one_le_two))
  have h₁ : ∀ i, s.h * norm₂ (step 1 i (s.Ω*s.U w)) ≤ 2*s.E/s.W w :=
    fun i => (le_div_iff₀' hW).mpr (s.weighted_step hw i)
  have hh := weighted_lower hk.test s.scale.pos hk.small hk.large hk.support s.weight
    (s.testU hw.le) (s.weightReg.mul (s.regU hw.le)) (by positivity) h₀ h₁
  refine (mul_le_mul_of_nonneg_left hh hW.le).trans_eq ?_
  field_simp
  ring

theorem local_act (hw : w.length + 3 ≤ s.m) (hk : KernelData k s.m s.d s.h C J)
    (x : Point) : |act k (s.U w) x| ≤ 2*C*(2*(s.A*s.E)) :=
  act_sup hk.test hk.one (s.coef hw) x

end Slice

end GsqgSingular.EarlyEnergy
