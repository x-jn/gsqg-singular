/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareGlueFrame
public import GsqgSingular.EarlyKernelAction
public import GsqgSingular.EarlyEnergyTerms

@[expose] public section

/-!
# From a tiny localized square integral to a pointwise jet estimate
-/

noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology ContDiff
namespace GsqgSingular.BareGlue
open EarlyEnergy
open EarlyKernel.LocalKernel (step_norm)
open GlobalEnergy (step axis jet Word box volume_box SupBound)
attribute [local instance] EarlyEnergy.planeHaar

variable {M h A B : ℝ} {f : Field} {n : ℕ}

theorem small_variation (hf : Differentiable ℝ f) (hA : 0 ≤ A)
    (ha : ∀ i x, |step 1 i f x| ≤ A) (x y : Point) :
    |f x - f y| ≤ 2*A * ‖x-y‖ := by
  rw [← Real.norm_eq_abs]
  exact (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
    (fun t _ => hf t) (fun t _ => step_norm hA fun i => ha i t) (mem_univ y) (mem_univ x)

theorem point_from_area (hf : Differentiable ℝ f) (ht : HasCompactSupport f)
    (hh : 0 < h) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ i x, |step 1 i f x| ≤ A) (he : area f ≤ (2*h*B)^2) (x : Point) :
    |f x| ≤ 2*A*h+B := by
  let b := |f x|-2*A*h
  have hi : Integrable (fun y => f (y - -x)^2) :=
    (Test.int_sq (f:=f) ⟨hf.continuous,ht⟩).comp_sub_right (-x)
  have h₁ (y : Point) (hy : y ∈ box h) : b ≤ |f (y - -x)| := by
    have hv := small_variation hf hA ha x (y - -x)
    rw [sub_neg_eq_add,show x - (y+x) = -y by abel,norm_neg] at hv
    have hr := hv.trans (mul_le_mul_of_nonneg_left (norm_box hy) (by positivity))
    rw [sub_neg_eq_add]
    exact sub_le_comm.mp ((abs_sub_abs_le_abs_sub _ _).trans hr)

  apply sub_le_iff_le_add'.mp
  change b ≤ B
  by_cases hb : b ≤ 0
  · exact hb.trans hB
  have hh' : (∫ _ in box h, b^2) ≤ ∫ y in box h, f (y - -x)^2 :=
    setIntegral_mono_on (continuousOn_const.integrableOn_compact
      (show IsCompact (box h) from isCompact_Icc)) hi.integrableOn
      (show MeasurableSet (box h) from measurableSet_Icc)
      fun y hy => sq_le_sq.mpr ((abs_of_pos (lt_of_not_ge hb)).le.trans (h₁ y hy))
  rw [setIntegral_const,volume_box hh.le,smul_eq_mul,← mul_pow] at hh'
  have h₂ : (∫ y in box h, f (y - -x)^2) ≤ area f :=
    (setIntegral_le_integral hi (Eventually.of_forall fun _ => sq_nonneg _)).trans_eq
      (area_translate f (-x))
  exact le_of_mul_le_mul_left (le_of_sq_le_sq (hh'.trans (h₂.trans he)) (by positivity))
    (show 0 < 2*h by positivity)

theorem derivative_between (hf : Differentiable ℝ f) (hh : 0 < h)
    (i : Bool) (x : Point) :
    ∃ y, ‖x-y‖ ≤ h ∧ step 1 i f y = (f (x+h • axis i) - f x) / h := by
  let p := fun s : ℝ => x + s • axis i
  have hp (s : ℝ) : HasDerivAt p ((1:ℝ) • axis i) s :=
    ((hasDerivAt_id' s).smul_const (axis i)).const_add x
  obtain ⟨s,hs,hd⟩ := exists_hasDerivAt_eq_slope (f ∘ p) (step 1 i f ∘ p)
    hh (hf.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
    (fun s _ => (hf _).hasFDerivAt.comp_hasDerivAt _ (hp s))
  refine ⟨p s,?_,?_⟩
  · have hv : ‖axis i‖ = 1 := by cases i <;> simp [axis,Prod.norm_def]
    rw [show x-p s = -(s • axis i) by unfold p; abel,
      norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos hs.1,hv,mul_one]
    exact hs.2.le
  simpa only [Function.comp_apply,p,zero_smul,add_zero,sub_zero] using hd


theorem derivative_from_neighbors (hf : Differentiable ℝ f)
    (hh : 0 < h) (hB : 0 ≤ B) (ha : ∀ x, |f x| ≤ A) (i : Bool)
    (hd : Differentiable ℝ (step 1 i f)) (hb : ∀ j x, |step 1 j (step 1 i f) x| ≤ B)
    (x : Point) : |step 1 i f x| ≤ 2*A/h + 2*B*h := by
  obtain ⟨y,hy,he⟩ := derivative_between hf hh i x
  have hs := (small_variation hd hB hb x y).trans
    (mul_le_mul_of_nonneg_left hy (by positivity))
  have ht : |step 1 i f y| ≤ 2*A/h := by
    rw [he,abs_div,abs_of_pos hh]
    exact div_le_div_of_nonneg_right
      (((abs_sub _ _).trans (add_le_add (ha _) (ha _))).trans_eq (two_mul _).symm) hh.le
  exact (sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans hs)).trans
    (add_le_add_left ht _)

/-- A strictly convex list of exponents. Its second difference
pays for the constants in the interpolation between adjacent orders. -/
def exponent (n : ℕ) : ℝ := 30000 - 800*(n:ℝ) + (n:ℝ)^2

def allowance (M : ℝ) (n : ℕ) := exp (-exponent n * M)

def mesh (M : ℝ) (n : ℕ) := exp (-(800 - 2*(n:ℝ))*M)

def all_orders (M Y : ℝ) (f : Field) : Prop :=
  ∀ w : Word, w.length ≤ 40 → ∀ x, |jet 1 w f x| ≤ Y*allowance M w.length

theorem allowance_left (M : ℝ) (n : ℕ) :
    allowance M n / mesh M (n+1) = allowance M (n+1) * exp (-M) := by
  rw [allowance,mesh,allowance,← exp_sub,← exp_add]
  unfold exponent
  congr 1
  push_cast
  ring

theorem allowance_right (M : ℝ) (n : ℕ) :
    allowance M (n+1) * mesh M n = allowance M n * exp (-M) := by
  rw [allowance,mesh,allowance,← exp_add,← exp_add]
  unfold exponent
  congr 1
  push_cast
  ring


theorem zero_mesh (hM : 0 ≤ M) {Y : ℝ} (hY : 1 ≤ Y) :
    exp (-80000*M) ≤ (2*mesh M 0 * (Y * (allowance M 0 * exp (-M))))^2 := by
  have hh : 0 < mesh M 0 := exp_pos _
  have ha : 0 < allowance M 0 := exp_pos _
  have hy : 0 < Y := zero_lt_one.trans_le hY
  have hb : mesh M 0 * (allowance M 0 * exp (-M)) ≤
      2*mesh M 0 * (Y * (allowance M 0 * exp (-M))) := by
    exact mul_le_mul (le_mul_of_one_le_left hh.le one_le_two)
      (le_mul_of_one_le_left (by positivity) hY) (by positivity) (by positivity)
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hb 2)
  rw [mesh,allowance, ← exp_add,← exp_add,← exp_natCast_mul]
  apply exp_le_exp.mpr
  norm_num [exponent]
  linarith

theorem four_exp (hM : 8 ≤ M) : 4*exp (-M) ≤ 1/2 := by
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith [add_one_le_exp M]

theorem small_multiple (hM : 8 ≤ M) {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    4 * (s * allowance M n * exp (-M)) ≤ s / 2 * allowance M n := by
  have h := mul_le_mul_of_nonneg_left (four_exp hM)
    (mul_nonneg hs (show 0 ≤ allowance M n from (exp_pos _).le))
  linarith only [h]


theorem top_allowance (hM : 0 ≤ M) :
    exp M ≤ allowance M 40 := by
  apply exp_le_exp.mpr
  norm_num [exponent]
  linarith

theorem low_allowance (hM : 0 ≤ M) (hn : n ≤ 12) :
    allowance M n ≤ exp (-15000*M) := by
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ hM
  have h₁ : (n:ℝ) ≤ 12 := by exact_mod_cast hn
  unfold exponent
  linarith [sq_nonneg (n:ℝ)]

theorem halve_orders (hM : 8 ≤ M) {Y : ℝ} (hY : 2 ≤ Y)
    (hf : Cb 40 f (exp M)) (ht : HasCompactSupport f)
    (he : area f ≤ exp (-80000*M)) (h : all_orders M Y f) :
    all_orders M (Y/2) f := by
  have hy : 0 < Y := by linarith
  have h₀ : 0 ≤ M := by linarith
  have hp (n : ℕ) : 0 ≤ Y * allowance M n := mul_nonneg hy.le (exp_pos _).le
  intro w hw x
  by_cases htop : w.length = 40
  · rw [htop]
    exact ((hf.bound w hw x).trans (top_allowance h₀)).trans
      (le_mul_of_one_le_left (exp_pos _).le (by linarith))
  cases w with
  | nil =>
    have hq := point_from_area (hf.reg.differentiable (by norm_num)) ht
      (show 0 < mesh M 0 from exp_pos _) (hp 1)
      (show 0 ≤ Y * (allowance M 0 * exp (-M)) from
        mul_nonneg hy.le (mul_nonneg (exp_pos _).le (exp_pos _).le))
      (fun i y => h [i] (by simp) y) (he.trans (zero_mesh h₀ (by linarith))) x

    change |f x| ≤ Y/2 * allowance M 0
    apply hq.trans
    have h₁ := allowance_right M 0
    have h₂ := mul_le_mul_of_nonneg_left (show (3:ℝ) ≤ 4 by norm_num)
      (mul_nonneg (hp 0) (exp_pos (-M)).le)
    linarith only [small_multiple hM hy.le 0,h₂,congrArg (Y * ·) h₁]
  | cons i w =>
    simp only [List.length_cons] at hw htop ⊢
    have hq := derivative_from_neighbors (jet_diff hf.reg (w := w) (by omega))
      (show 0 < mesh M (w.length+1) from exp_pos _) (hp (w.length+2))
      (h w (by omega)) i (jet_diff hf.reg (w := i::w) (by simp only [List.length_cons]; omega))
      (fun j y => h (j::i::w) (by simp only [List.length_cons]; omega) y) x
    apply hq.trans
    apply le_trans _ (small_multiple hM hy.le (w.length+1))
    have h₁ := allowance_left M w.length
    have h₂ := allowance_right M (w.length+1)
    apply le_of_eq
    calc
      _ = 2*Y*(allowance M w.length / mesh M (w.length+1)) +
          2*Y*(allowance M (w.length+2)*mesh M (w.length+1)) := by ring
      _ = 4*(Y*allowance M (w.length+1)*exp (-M)) := by rw [h₁,h₂]; ring


theorem area_interpolation (hM : 8 ≤ M) (hf : Cb 40 f (exp M))
    (ht : HasCompactSupport f) (he : area f ≤ exp (-80000*M)) :
    SupBound 1 12 f (exp (-15000*M)) := by
  have h₀ : 0 ≤ M := by linarith
  have hh (N : ℕ) : all_orders M (2^N) f → all_orders M 1 f := by
    induction N with
    | zero => simp
    | succ N ih =>
      intro h
      have hN : (2:ℝ) ≤ 2^(N+1) := by
        simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 from one_le_two) (by omega : 1 ≤ N+1)
      have h' := halve_orders hM hN hf ht he h
      rw [pow_succ,mul_div_cancel_right₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h'
      exact ih h'
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (exp (30001*M)) (by norm_num : (1:ℝ) < 2)
  have h : all_orders M (2^N) f := by
    intro w hw x
    apply (hf.bound w hw x).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hN.le
      (show 0 ≤ allowance M w.length from (exp_pos _).le))
    rw [allowance,← exp_add]
    have hn : (w.length:ℝ) ≤ 40 := by exact_mod_cast hw
    have ha : exponent w.length ≤ 30000 := by
      unfold exponent
      nlinarith [Nat.cast_nonneg (α := ℝ) w.length]
    exact exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right ha h₀])
  intro w hw x
  have h' := hh N h w (by omega) x
  rw [one_mul] at h'
  exact h'.trans (low_allowance h₀ hw)

end GsqgSingular.BareGlue
