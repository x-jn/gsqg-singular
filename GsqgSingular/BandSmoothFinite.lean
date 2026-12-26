/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothWeight
public import GsqgSingular.BandSmoothJet

@[expose] public section

/-!
# Finite order inversion with a homogeneous bound

Only a finite list of Fourier moments is required here. The bound
retains the size of the inhomogeneous datum.
-/

noncomputable section
open Set MeasureTheory Filter Real
open scoped FourierTransform ContDiff
namespace GsqgSingular.Band.Smooth
open Horizontal VerticalJet

variable {f : ℝ → ℂ} {m : ℕ} {C q R ε : ℝ}

theorem reconstruct_finite (hf : Integrable f) (h : Decays f ((m:ℝ)+2) C) :
    f =ᵐ[volume] reconstruct f ∧ ContDiff ℝ m (reconstruct f) ∧
    ∀ n ≤ m, ∀ x : ℝ, ‖iteratedDeriv n (reconstruct f) x‖ ≤
      (2*π)^n * (C * tailMass) := by
  have H (n : ℕ) (hn : n ≤ m) :=
    Decays.moment hf n (h.weaken (add_le_add (Nat.cast_le.mpr hn) le_rfl) le_rfl)
  have hi : Integrable (𝓕 f) := by
    apply (integrable_norm_iff (continuous_fourier_of_integrable hf).aestronglyMeasurable).mp
    simpa only [pow_zero,one_mul] using (H 0 (Nat.zero_le _)).1
  refine ⟨inverse_ae hf hi,?_⟩
  rw [reconstruct,Real.fourierInv_eq_fourier_comp_neg]
  have h₁ (n : ℕ) (hn : (n:ℕ∞) ≤ m) :
      Integrable (fun x : ℝ => ‖x‖ ^ n * ‖𝓕 f (-x)‖) := by
    simpa only [norm_neg] using (H n (Nat.cast_le.mp hn)).1.comp_neg
  have h₂ (n : ℕ) (hn : (n:ℕ∞) ≤ m) :
      Integrable (fun x : ℝ => x^n • 𝓕 f (-x)) := by
    refine (integrable_norm_iff (by have := continuous_fourier_of_integrable hf; fun_prop)).mp ?_
    simpa only [norm_smul,norm_pow] using h₁ n hn
  refine ⟨?_,fun n hn x => ?_⟩
  · simpa using Real.contDiff_fourier (N := (m:ℕ∞)) h₁
  rw [Real.iteratedDeriv_fourier (N := (m:ℕ∞)) h₂ (Nat.cast_le.mpr hn)]
  refine (Real.norm_fourier_le_integral_norm _ x).trans ?_
  have he : (∫ v : ℝ, ‖v‖ ^ n * ‖𝓕 f (-v)‖) = ∫ v : ℝ, ‖v‖ ^ n * ‖𝓕 f v‖ := by
    simpa only [norm_neg] using integral_neg_eq_self (fun v : ℝ => ‖v‖ ^ n * ‖𝓕 f v‖) volume
  have hh := mul_le_mul_of_nonneg_left (H n hn).2 (by positivity : 0 ≤ (2*π)^n)
  rw [← he,← integral_const_mul] at hh
  refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun v => ?_))) hh
  simp [norm_pow,mul_pow,mul_assoc,abs_of_nonneg pi_nonneg]

def cost (m : ℕ) := jetSum (fun n => (2*π)^n * tailMass) m

theorem cost_nonneg (m : ℕ) : 0 ≤ cost m := by
  unfold cost jetSum
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem reconstruct_jet (s : Scales q R ε) (hf : Integrable f)
    (h : Decays f ((m:ℝ)+2) C) :
    f =ᵐ[volume] reconstruct f ∧ JetBound ε (reconstruct f) m (cost m * C) := by
  obtain ⟨he,hd,hb⟩ := reconstruct_finite hf h
  refine ⟨he,(jet_bound_of_derivatives s hd _ (fun n hn z _ => hb n hn z)).weaken ?_⟩
  rw [cost,jetSum,jetSum,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [show (2*π)^i.val * (C * tailMass) = ((2*π)^i.val * tailMass) * C by ring,
    abs_mul,abs_of_nonneg h.nonneg]

end GsqgSingular.Band.Smooth
