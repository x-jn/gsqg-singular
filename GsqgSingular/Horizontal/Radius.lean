/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.Path

@[expose] public section

/-!
# Changing the horizontal analytic radius

A radius gap d pays n additional horizontal derivatives at the familiar
cost n! / d^n. The scale and the time weight can change at the same time.
All comparisons use the full supremum in time before integration.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.Horizontal
open VerticalJet

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {E : Set ℝ} [CompactSpace E] {m : ℕ} {μ : Measure ℝ}
    {f : ℝ → C(T, Jet E m)}

/-- Multiplication by the Fourier symbol of ∂ₓⁿ, without the scale. -/
def dxPow (n : ℕ) (f : ℝ → C(T, Jet E m)) (k : ℝ) : C(T, Jet E m) :=
  ((k : ℂ) * Complex.I) ^ n • f k

omit [CompactSpace T] in
theorem A_dxPow (n : ℕ) (ω k : ℝ) (t : T) :
    A ω k (dxPow n f k t) = |k| ^ n * A ω k (f k t) := by
  change A ω k ((((k : ℂ) * Complex.I) ^ n) • f k t) = _
  rw [A_smul, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]

theorem exp_moment {ρ σ d : ℝ} (hd : 0 < d) (hgap : σ + d ≤ ρ) (n : ℕ) (k : ℝ) :
    Real.exp (σ * |k|) * |k| ^ n ≤
      (d ^ n)⁻¹ * n.factorial * Real.exp (ρ * |k|) := by
  have hn : 0 < (n.factorial : ℝ) := by positivity
  have hb : (d * |k|)^n ≤ Real.exp (d * |k|) * n.factorial :=
    (div_le_iff₀ hn).mp (Real.pow_div_factorial_le_exp _ (mul_nonneg hd.le (abs_nonneg _)) n)
  rw [mul_assoc, le_inv_mul_iff₀ (pow_pos hd _), mul_left_comm, ← mul_pow]
  refine (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc, ← Real.exp_add, ← add_mul, mul_comm _ (n.factorial : ℝ)]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_monotone (mul_le_mul_of_nonneg_right hgap (abs_nonneg _))) hn.le

namespace Weights

variable {W V : Weights T}

theorem finite_of_envelope_le {g : ℝ → C(T, Jet E m)}
    (hf : W.Finite μ f) (hg : AEStronglyMeasurable g μ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ k ∂μ, V.envelope k (g k) ≤ C * W.envelope k (f k)) :
    V.Finite μ g ∧ V.mass μ g ≤ ENNReal.ofReal C * W.mass μ f := by
  have hb : V.mass μ g ≤ ENNReal.ofReal C * W.mass μ f := by
    rw [mass, mass, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [h] with k hk
    rw [← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal hk
  exact ⟨⟨hg, hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.finite)⟩, hb⟩

theorem Finite.mono (hf : W.Finite μ f) (hω : ∀ t, V.ω t ≤ W.ω t)
    (hρ : ∀ t, V.ρ t ≤ W.ρ t) (hw : ∀ t, W.w t ≤ V.w t) :
    V.Finite μ f ∧ V.mass μ f ≤ W.mass μ f := by
  have he (k : ℝ) : V.envelope k (f k) ≤ 1 * W.envelope k (f k) := by
    rw [one_mul]
    refine V.envelope_le _ _ (W.envelope_nonneg _ _) fun t => ?_
    refine le_trans ?_ (W.le_envelope k (f k) t)
    exact mul_le_mul (div_le_div₀ (Real.exp_pos _).le
      (Real.exp_monotone (mul_le_mul_of_nonneg_right (hρ t) (abs_nonneg _))) (W.w_pos t) (hw t))
      (A_mono (V.ω_pos t).le (hω t) _ _) (A_nonneg (V.ω_pos t).le _ _) (W.factor_pos _ _).le
  simpa only [ENNReal.ofReal_one, one_mul] using
    (finite_of_envelope_le hf hf.measurable zero_le_one (ae_of_all _ he))

theorem Finite.shrink (hf : W.Finite μ f) {d : ℝ} (hd : 0 < d)
    (hω : ∀ t, V.ω t ≤ W.ω t) (hρ : ∀ t, V.ρ t + d ≤ W.ρ t)
    (hw : ∀ t, W.w t ≤ V.w t) (n : ℕ) :
    V.Finite μ (dxPow n f) ∧ V.mass μ (dxPow n f) ≤
      ENNReal.ofReal ((d ^ n)⁻¹ * n.factorial) * W.mass μ f := by
  let C := (d ^ n)⁻¹ * (n.factorial : ℝ)
  have hC : 0 ≤ C := by unfold C; positivity
  have hm : AEStronglyMeasurable (dxPow n f) μ :=
    (show Continuous (fun k : ℝ => ((k:ℂ) * Complex.I)^n) by fun_prop).aestronglyMeasurable.smul
      hf.measurable
  refine finite_of_envelope_le hf hm hC (ae_of_all _ fun k => ?_)
  refine V.envelope_le _ _ (mul_nonneg hC (W.envelope_nonneg _ _)) fun t => ?_
  have he : V.factor k t * |k|^n ≤ C * W.factor k t := by
    rw [factor, factor, div_mul_eq_mul_div, ← mul_div_assoc]
    exact div_le_div₀ (mul_nonneg hC (Real.exp_pos _).le) (exp_moment hd (hρ t) n k)
      (W.w_pos t) (hw t)
  rw [A_dxPow, ← mul_assoc]
  refine (mul_le_mul he (A_mono (V.ω_pos t).le (hω t) _ _) (A_nonneg (V.ω_pos t).le _ _)
    (mul_nonneg hC (W.factor_pos _ _).le)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (W.le_envelope k (f k) t) hC

end Weights
end GsqgSingular.Horizontal
