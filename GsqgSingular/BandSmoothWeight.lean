/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothFourier

@[expose] public section

/-!
# Polynomial Fourier decay and the smooth representative

All transforms use the vertical variable. The reconstruction estimate
loses two powers to make the resulting majorant integrable.
-/

noncomputable section
open Set MeasureTheory Filter Real
open scoped FourierTransform ContDiff
namespace GsqgSingular.Band.Smooth

def W (r x : ℝ) := (1 + |x|) ^ r
def tail (x : ℝ) := (1 + x^2)⁻¹
def tailMass := ∫ x, tail x

structure Decays (f : ℝ → ℂ) (r C : ℝ) : Prop where
  nonneg : 0 ≤ C
  bound : ∀ x, W r x * ‖𝓕 f x‖ ≤ C

variable {r u C D : ℝ} {f : ℝ → ℂ}

theorem tail_integrable : Integrable tail := integrable_inv_one_add_sq

theorem tail_pos (x : ℝ) : 0 < tail x := by unfold tail; positivity

theorem tail_le_one (x : ℝ) : tail x ≤ 1 := by
  rw [tail,inv_le_one₀ (by positivity)]
  exact le_add_of_nonneg_right (sq_nonneg x)

theorem tailMass_nonneg : 0 ≤ tailMass :=
  integral_nonneg (fun x => (tail_pos x).le)

theorem W_pos (r x : ℝ) : 0 < W r x := by unfold W; positivity

@[simp] theorem W_zero (x : ℝ) : W 0 x = 1 := by simp [W]

theorem W_add (r u x : ℝ) : W (r+u) x = W r x * W u x :=
  rpow_add (by positivity) r u

theorem W_mono (h : r ≤ u) (x : ℝ) : W r x ≤ W u x :=
  rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (abs_nonneg x)) h

theorem W_split (hr : 0 ≤ r) (x y : ℝ) : W r x ≤ W r y * W r (x-y) := by
  unfold W
  rw [← mul_rpow (by positivity) (by positivity)]
  apply rpow_le_rpow (by positivity) _ hr
  have ht : |x| ≤ |y| + |x-y| := by
    simpa only [add_sub_cancel] using abs_add_le y (x-y)
  linarith only [ht,mul_nonneg (abs_nonneg y) (abs_nonneg (x-y))]

theorem W_nat_le (n : ℕ) (x : ℝ) :
    W n x ≤ 2 ^ n * (1+|x|^n) := by
  rw [W,rpow_natCast]
  rcases le_total |x| 1 with hx | hx
  · exact (pow_le_pow_left₀ (by positivity) (show 1+|x| ≤ 2 by linarith) n).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
  refine (pow_le_pow_left₀ (by positivity) (show 1+|x| ≤ 2*|x| by linarith) n).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

theorem Decays.weaken (h : Decays f u C) (hru : r ≤ u) (hCD : C ≤ D) : Decays f r D :=
  ⟨h.nonneg.trans hCD,fun x => (mul_le_mul_of_nonneg_right (W_mono hru x)
    (norm_nonneg _)).trans ((h.bound x).trans hCD)⟩

theorem Decays.base (hf : (∫ x, ‖f x‖) ≤ C) : Decays f 0 C := by
  refine ⟨(integral_nonneg (fun _ => norm_nonneg _)).trans hf,fun x => ?_⟩
  rw [W_zero,one_mul]
  exact (Real.norm_fourier_le_integral_norm f x).trans hf

theorem Decays.tail (h : Decays f (r+2) C) (x : ℝ) :
    W r x * ‖𝓕 f x‖ ≤ C * Smooth.tail x := by
  rw [Smooth.tail,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  refine le_trans ?_ (h.bound x)
  rw [W_add,mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (W_pos _ _).le
  rw [W,rpow_two]
  nlinarith [abs_nonneg x,sq_abs x]

theorem Decays.moment (hf : Integrable f) (n : ℕ) (h : Decays f ((n:ℝ)+2) C) :
    Integrable (fun x => ‖x‖ ^ n * ‖𝓕 f x‖) ∧
    (∫ x, ‖x‖ ^ n * ‖𝓕 f x‖) ≤ C * tailMass := by
  have hi := tail_integrable.const_mul C
  have hm := continuous_fourier_of_integrable hf
  have hb (x : ℝ) : ‖x‖ ^ n * ‖𝓕 f x‖ ≤ C * Smooth.tail x := by
    refine le_trans ?_ (h.tail x)
    rw [W,rpow_natCast,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
      (le_add_of_nonneg_left zero_le_one) _) (norm_nonneg _)
  have hn : Integrable (fun x => ‖x‖ ^ n * ‖𝓕 f x‖) := by
    refine hi.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    simpa only [Real.norm_of_nonneg (show 0 ≤ ‖x‖ ^ n * ‖𝓕 f x‖ by positivity)] using hb x
  refine ⟨hn,?_⟩
  simpa only [integral_const_mul,tailMass] using integral_mono hn hi hb

def reconstruct (f : ℝ → ℂ) : ℝ → ℂ := 𝓕⁻ (𝓕 f)

theorem reconstruct_spec (hf : Integrable f) (M : ℕ → ℝ)
    (h : ∀ n : ℕ, Decays f ((n:ℝ)+2) (M n)) :
    f =ᵐ[volume] reconstruct f ∧ ContDiff ℝ ∞ (reconstruct f) ∧
    ∀ n : ℕ, ∀ x : ℝ, ‖iteratedDeriv n (reconstruct f) x‖ ≤
      (2 * π)^n * (M n * tailMass) := by
  have H (n : ℕ) := Decays.moment hf n (h n)
  have hi : Integrable (𝓕 f) := by
    apply (integrable_norm_iff (continuous_fourier_of_integrable hf).aestronglyMeasurable).mp
    simpa only [pow_zero,one_mul] using (H 0).1
  refine ⟨inverse_ae hf hi,?_⟩
  rw [reconstruct,Real.fourierInv_eq_fourier_comp_neg]
  have h₁ (n : ℕ) : Integrable (fun x : ℝ => ‖x‖ ^ n * ‖𝓕 f (-x)‖) := by
    simpa only [norm_neg] using (H n).1.comp_neg
  have h₂ (n : ℕ) : Integrable (fun x : ℝ => x^n • 𝓕 f (-x)) := by
    refine (integrable_norm_iff (by have := continuous_fourier_of_integrable hf; fun_prop)).mp ?_
    simpa only [norm_smul,norm_pow] using h₁ n
  refine ⟨Real.contDiff_fourier (N := ⊤) (fun n _ => h₁ n),fun n x => ?_⟩
  rw [Real.iteratedDeriv_fourier (N := ⊤) (fun n _ => h₂ n) (by simp)]
  refine (Real.norm_fourier_le_integral_norm _ x).trans ?_
  have he : (∫ v : ℝ, ‖v‖ ^ n * ‖𝓕 f (-v)‖) = ∫ v : ℝ, ‖v‖ ^ n * ‖𝓕 f v‖ := by
    simpa only [norm_neg] using integral_neg_eq_self (fun v : ℝ => ‖v‖ ^ n * ‖𝓕 f v‖) volume
  have hh := mul_le_mul_of_nonneg_left (H n).2 (by positivity : 0 ≤ (2*π)^n)
  rw [← he,← integral_const_mul] at hh
  refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun v => ?_))) hh
  simp [norm_pow,mul_pow,mul_assoc,abs_of_nonneg pi_nonneg]

end GsqgSingular.Band.Smooth
