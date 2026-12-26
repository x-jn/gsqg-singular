/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FrameGrowth
public import GsqgSingular.TimeChange
public import GsqgSingular.ScalesOrder

@[expose] public section

/-!
# Activation estimates for the physical stretch

Integrate the longitudinal strain of an admissible stage on the last
time window. Before that window the growth ratio controls the stretch
by its value at the start of the window.
-/

noncomputable section
open Set Filter Real
open scoped Topology
namespace GsqgSingular.StripLimit
open Scales LayerScale

variable {α b c C c' C' A τ : ℝ} {n i : ℕ} {g : Lengths}

/-- Integrated bounds on the log stretch. The time argument is the
positive remaining time. These are derived below from the frame system. -/
def EndStretch (b c C A : ℝ) (n : ℕ) (g : Lengths) : Prop :=
  ∀ i ≤ n, ∀ τ ∈ Icc 0 (T b), τ ≤ A * window b 40 i →
    log (g i (T b)) - log (g i (T b - τ)) ∈
      Icc (c * (τ / window b 39 i)) (C * (τ / window b 39 i))

theorem forty_eq (b : ℝ) (i : ℕ) : window b 40 i = L b i * window b 39 i := by
  rw [window, window, show (40:ℝ) = 39 + 1 by norm_num,
    Real.rpow_add_one (L_pos b i).ne']
  ring

theorem endStretch_of_stages {y : ℕ → FrameChain.Stage b}
    (h : ∀ i ≤ n, (y i).admissible c C A i) :
    EndStretch b c C A n (FrameChain.lengths y) := by
  intro i hi τ hτ hwin
  let a := T b - τ
  let p := fun t => MovingFrame.chi ((y i).M t) ((y i).F.e t)
  let u := fun t => log ((y i).F.g t)
  have hsub : Icc a (T b) ⊆ Icc (0:ℝ) (T b) := Icc_subset_Icc_left (sub_nonneg.mpr hτ.2)
  have hd (t : ℝ) (ht : t ∈ Icc a (T b)) :
      HasDerivWithinAt u (p t) (Icc a (T b)) t := by
    have hp := ((y i).F.positive _ (hsub ht)).ne'
    refine ((((y i).F.dg _ (hsub ht)).log hp).mono hsub).congr_deriv ?_
    exact mul_div_cancel_right₀ _ hp
  have hi' : Icc a (T b) ⊆ LaterStretch.interval (T b) A (L b i) (H b i) := by
    rw [window, show (40:ℝ) = ((40:ℕ):ℝ) by norm_num, Real.rpow_natCast,
      ← mul_div_assoc] at hwin
    exact Icc_subset_Icc_left (sub_le_sub_left hwin _)
  have hp (t : ℝ) (ht : t ∈ Icc a (T b)) :
      c / window b 39 i ≤ p t ∧ p t ≤ C / window b 39 i := by
    have hm : LaterStretch.Member c C A (L b i) (H b i)
        (Ladder.p (L b 0) i) (y i).F (y i).ref := h i hi
    have hchi := hm.chi t (hi' ht)
    rw [window, show (39:ℝ) = ((39:ℕ):ℝ) by norm_num, Real.rpow_natCast,
      div_div_eq_mul_div, div_div_eq_mul_div]
    simpa only [p, inv_pow, div_eq_mul_inv, mul_assoc] using hchi
  have ha : a ≤ T b := sub_le_self _ hτ.1
  have h₁ := TimeChange.line_bound hd (fun t ht => (hp t ht).1)
    (left_mem_Icc.mpr ha) (right_mem_Icc.mpr ha) ha
  have h₂ := TimeChange.line_bound (fun t ht => (hd t ht).neg)
    (fun t ht => neg_le_neg (hp t ht).2) (left_mem_Icc.mpr ha) (right_mem_Icc.mpr ha) ha
  rw [show T b - a = τ by unfold a; ring] at h₁ h₂
  change c * (τ / window b 39 i) ≤ u (T b) - u a ∧ u (T b) - u a ≤ C * (τ / window b 39 i)
  simp only [Pi.neg_apply, div_eq_mul_inv] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

theorem large_enough (hb : 0 < b) (hA : 0 < A) :
    ∃ N : ℕ, ∀ i ≥ N, window b 39 i ≤ A * window b 40 i := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (((tendsto_L hb).const_mul_atTop hA).eventually_ge_atTop 1)
  refine ⟨N, fun i hi => ?_⟩
  rw [forty_eq, ← mul_assoc]
  exact le_mul_of_one_le_left (window_pos _ _ _).le (hN i hi)

theorem rate_on (ha : 0 < α) (hC : 0 < C)
    (hg : Growth b c' C' n g) (he : EndStretch b c C A n g)
    (hi : i ≤ n) (ht : τ ∈ Icc 0 (T b)) (hw : window b 39 i ≤ A * window b 40 i)
    (hτ : τ ≤ window b 39 i) :
    (exp (-C)) ^ α * H b (i+1) ≤ rate α b g (i+1) (T b - τ) := by
  have h₀ := hg.pos hi (show T b - τ ∈ Icc 0 (T b) from
    ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩)
  have h₁ := hg.pos hi (right_mem_Icc.mpr (T_pos _).le)
  have h₂ := (he i hi τ ht (hτ.trans hw)).2.trans
    (mul_le_of_le_one_right hC.le ((div_le_one (window_pos _ _ _)).mpr hτ))
  have h₃ : exp (-C) ≤ g i (T b - τ) / g i (T b) := by
    rw [← exp_log (div_pos h₀ h₁), Real.log_div h₀.ne' h₁.ne', exp_le_exp]
    linarith only [h₂]
  rw [rate, mul_comm _ (H b (i+1))]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (exp_pos _).le h₃ ha.le) (H_pos _ _).le

theorem rate_off (ha : 0 < α) (hA : 0 < A)
    (hg : Growth b c' C' n g) (he : EndStretch b c C A n g)
    (hi : i ≤ n) (ht : τ ∈ Icc 0 (T b)) (hτ : A * window b 40 i ≤ τ) :
    rate α b g (i+1) (T b - τ) ≤
      (2:ℝ) ^ α * (H b (i+1) * exp (-(α*c*A) * L b i)) := by
  let s := A * window b 40 i
  have hs : s ∈ Icc 0 (T b) := ⟨(mul_pos hA (window_pos _ _ _)).le,hτ.trans ht.2⟩
  have h₀ := hg.pos hi (show T b - τ ∈ Icc 0 (T b) from
    ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩)
  have h₁ := hg.pos hi (right_mem_Icc.mpr (T_pos _).le)
  have h₂ := hg.pos hi (show T b - s ∈ Icc 0 (T b) from
    ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩)
  have h₃ := (he i hi s hs le_rfl).1
  have hs' : s / window b 39 i = A * L b i := by
    rw [show s = A * window b 40 i from rfl, forty_eq, ← mul_assoc,
      mul_div_cancel_right₀ _ (window_pos _ _ _).ne']
  rw [hs'] at h₃
  have h₄ : g i (T b - s) / g i (T b) ≤ exp (-(c*A) * L b i) := by
    rw [← exp_log (div_pos h₂ h₁), Real.log_div h₂.ne' h₁.ne', exp_le_exp]
    linarith only [h₃]
  have h₅ := hg.ratio i hi (T b-τ) (T b-s) (sub_nonneg.mpr ht.2)
    (sub_le_sub_left hτ _) (sub_le_self _ hs.1)
  have h₆ : g i (T b-τ) / g i (T b) ≤ 2 * exp (-(c*A) * L b i) := by
    refine (div_le_div_of_nonneg_right h₅ h₁.le).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h₄ (by norm_num)
  rw [rate]
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (div_pos h₀ h₁).le h₆ ha.le) (H_pos _ _).le).trans_eq ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (exp_pos _).le,
    Real.rpow_def_of_pos (exp_pos _), log_exp,
    show -(c*A) * L b i * α = -(α*c*A) * L b i by ring]
  ring

end GsqgSingular.StripLimit
