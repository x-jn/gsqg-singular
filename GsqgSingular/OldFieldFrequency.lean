/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldPlaneWave
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# Varying the frequency in the coefficient, with no loss in the phase

The first moment of the differentiated exterior kernel is finite.
Consequently the lower left entry at the center is Lipschitz in the
frequency, with the amplitudes fixed. No horizontal support is required.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff
namespace GsqgSingular.OldField
open PV MovingFrame Stretch
open PV.Convolution (correction_derivative correction_derivative_zero)

variable {α A D L B : ℝ} {f g : Field}

theorem localK_moment (ha : 1 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ i z,
    radius z * ‖fderiv ℝ (localK α i) (-z)‖ ≤
      C * (exterior (small/4)).indicator (fun y => radius y ^ (-1-α)) z := by
  obtain ⟨C,hC,h⟩ := correction_derivative ha 1
  refine ⟨C,hC,fun i z => ?_⟩
  rw [← norm_iteratedFDeriv_one]
  by_cases hz : z ∈ exterior (small/4)
  · rw [indicator_of_mem hz]
    have hr : 0 < radius z := (show 0 < small/4 by have := small_pos; positivity).trans hz
    have hh := h small small_pos _ identity_radius i (-z) (by rwa [radius_neg])
    rw [radius_neg] at hh
    refine (mul_le_mul_of_nonneg_left hh hr.le).trans_eq ?_
    rw [mul_left_comm,mul_comm (radius z),← Real.rpow_add_one hr.ne',
      show (-1:ℝ) - (α+((1:ℕ):ℝ)) + 1 = -1-α by push_cast; ring]
  · have hr : radius (-z) < small/2 := by
      rw [radius_neg]
      have hu := le_of_not_gt (show ¬ small/4 < radius z from hz)
      linarith [small_pos]
    rw [indicator_of_notMem hz,localK,correction_derivative_zero α small_pos identity_radius i 1 hr,
      norm_zero,mul_zero,mul_zero]

theorem β₁_lipschitz (ha : 1 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A B L : ℝ} {f g : Field},
    Uniform A f → Uniform B g → 0 ≤ L → (∀ z, |f z - g z| ≤ L*radius z) →
    |β₁ α f - β₁ α g| ≤ C*L := by
  obtain ⟨C,hC,hm⟩ := localK_moment ha
  have hr : 0 < small/4 := by have := small_pos; positivity
  refine ⟨C * farMass α (small/4),mul_pos hC (farMass_pos ha hr),?_⟩
  intro A B L f g hf hg hL he
  have hu : Uniform (A+B) (f-g) :=
    hf.sub hg (fun z => (abs_sub _ _).trans (add_le_add (hf.bound z) (hg.bound z)))
  let T := (exterior (small/4)).indicator (fun y => radius y ^ (-1-α))
  let K := fderiv ℝ (localK α true)
  have hi : Integrable T :=
    (far_integrable ha hr).integrable_indicator (exterior_measurable _)
  have ht : (∫ z, T z) = farMass α (small/4) := by
    unfold T
    rw [integral_indicator (exterior_measurable _),far_integral ha hr]
  have hb : ‖applyKernel K (f-g) 0‖ ≤ C*farMass α (small/4)*L := by
    unfold applyKernel
    have hh (z : Point) : ‖(f-g) z • K (0-z)‖ ≤ (L*C)*T z := by
      rw [norm_smul,Real.norm_eq_abs,Pi.sub_apply,zero_sub]
      refine (mul_le_mul_of_nonneg_right (he z) (norm_nonneg _)).trans ?_
      rw [mul_assoc,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hm true z) hL
    refine (norm_integral_le_of_norm_le (hi.const_mul (L*C)) (Eventually.of_forall hh)).trans_eq ?_
    rw [integral_const_mul,ht]
    ring
  have h₀ := safe_derivative ha hu.measurable hu.bound true 0
  have hd := ((hu.smooth ha).differentiable (by simp) 0).hasFDerivAt.snd
  change fderiv ℝ (fun y => (safe α (f-g) y).2) 0 = applyKernel K (f-g) 0 at h₀
  rw [hd.fderiv,safe_sub ha hf hg,fderiv_sub
    ((hf.smooth ha).differentiable (by simp) 0) ((hg.smooth ha).differentiable (by simp) 0)] at h₀
  rw [← h₀] at hb
  have hc := ContinuousLinearMap.le_of_opNorm_le _ hb (1,0)
  rw [show ‖((1,0) : Point)‖ = 1 by simp [Prod.norm_def],mul_one] at hc
  exact hc

theorem mode_diff {a b : ℝ → ℝ} (h : ∀ y, |a y| + |b y| ≤ A) (κ l : ℝ) (z : Point) :
    |mode κ a b z - mode l a b z| ≤ (A*|κ-l|)*radius z := by
  have hA : 0 ≤ A := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (h z.2)
  rw [mode,mode,add_sub_add_comm,← mul_sub,← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le _ _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le _ _) (abs_nonneg _))).trans ?_
  rw [← add_mul,← sub_mul,abs_mul,← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (h z.2) (abs_nonneg _))
    ((norm_fst_le z).trans (norm_le_radius z)) (abs_nonneg _) (by positivity)

theorem frequency_cost (ha : 1 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : ℝ} {a b : ℝ → ℝ}, Measurable a → Measurable b →
      (∀ y, a (-y) = a y) → (∀ y, b (-y) = -b y) → (∀ y, |a y| + |b y| ≤ A) →
      ∀ κ l : ℝ, |β₁ α (mode κ a b) - β₁ α (mode l a b)| ≤ C*(A*|κ-l|) := by
  obtain ⟨C,hC,hc⟩ := β₁_lipschitz ha
  refine ⟨C,hC,fun {A a b} h₁ h₂ h₃ h₄ h κ l => ?_⟩
  have hp := harmonic_mode h₁ h₂ h₃ h₄ h
  exact hc (hp κ).toUniform (hp l).toUniform
    (mul_nonneg (hp κ).nonneg (abs_nonneg _)) (mode_diff h κ l)

end GsqgSingular.OldField
end
