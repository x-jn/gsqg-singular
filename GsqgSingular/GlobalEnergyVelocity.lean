/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.GlobalEnergyEmbedding
public import GsqgSingular.PVCommutator

@[expose] public section

/-!
# The scaled periodic velocity satisfies the operator estimates

The H¹ estimate uses an exact Fourier argument and includes the zero
mode. The sup and diagonal estimates use the real-space commutator,
with a length scale equal to the instantaneous width.
-/

noncomputable section
open MeasureTheory Set
open scoped Real ContDiff
namespace GsqgSingular.GlobalEnergy
open LocalComparison

def proj : Bool → Point →L[ℝ] ℝ
  | false => ContinuousLinearMap.fst ℝ ℝ ℝ
  | true => ContinuousLinearMap.snd ℝ ℝ ℝ

def rotated : Bool → Mode → ℝ
  | false => Synthesis.west
  | true => Synthesis.north

def scaled (α δ : ℝ) (i : Bool) (f : Field) : Field :=
  fun x => δ ^ (α - 1) * proj i (Synthesis.velocity α f x)

def opConstant (α : ℝ) : ℝ := 2 + 12 / (α * (α - 1))

variable {δ α A : ℝ} {f a : Field}

theorem opConstant_ge (hα : 1 < α) : 2 ≤ opConstant α := by
  unfold opConstant
  have := sub_pos.mpr hα
  have := zero_lt_one.trans hα
  exact le_add_of_nonneg_right (by positivity)

theorem proj_le (i : Bool) (z : Point) : |proj i z| ≤ ‖z‖ := by
  rw [← Real.norm_eq_abs]
  cases i
  · exact norm_fst_le z
  · exact norm_snd_le z

theorem rotated_le (i : Bool) (k : Mode) : |rotated i k| ≤ freq k := by
  cases i
  · simpa only [rotated, Synthesis.west, abs_neg] using abs_snd_le_freq k
  · exact abs_fst_le_freq k

theorem scaled_reg (hu : α ≤ 2) (hf : SmoothPeriodic f) (δ : ℝ) (i : Bool) :
    SmoothPeriodic (scaled α δ i f) := by
  have hv := Synthesis.velocity_smooth hu hf
  refine ⟨contDiff_const.mul ((proj i).contDiff.comp hv), ?_⟩
  intro x k
  simp only [scaled, Synthesis.velocity_periodic α f x k]

theorem scaled_fourier (hu : α ≤ 2) (hf : SmoothPeriodic f) (δ : ℝ) (i : Bool) (k : Mode) :
    fourier (scaled α δ i f) k =
      Complex.I * ((δ ^ (α - 1) * rotated i k * symbol α k : ℝ) : ℂ) * fourier f k := by
  have hs (a : ℝ) (g : Field) :
      fourier (fun z => a * g z) k = (a : ℂ) * fourier g k := by
    simp only [fourier, Complex.ofReal_mul, mul_assoc, integral_const_mul, mul_smul_comm]
  unfold scaled
  rw [hs (δ ^ (α - 1)) (fun z => proj i (Synthesis.velocity α f z))]
  have hv := Synthesis.velocity_law hu hf k
  cases i
  · change (↑(δ ^ (α - 1)) : ℂ) * fourier (fun z => (Synthesis.velocity α f z).1) k = _
    rw [hv.1, rotated, Synthesis.west]
    push_cast
    ring
  · change (↑(δ ^ (α - 1)) : ℂ) * fourier (fun z => (Synthesis.velocity α f z).2) k = _
    rw [hv.2, rotated, Synthesis.north]
    push_cast
    ring

theorem scaled_commute (hu : α ≤ 2) (hf : SmoothPeriodic f) (δ : ℝ) (i j : Bool) :
    step δ j (scaled α δ i f) = scaled α δ i (step δ j f) := by
  have hv := scaled_reg hu hf δ i
  have hd := step_reg hf δ j
  have h₁ := step_reg hv δ j
  have h₂ := scaled_reg hu hd δ i
  apply FourierUnique.fourier_injective h₁.1.continuous h₂.1.continuous h₁.2 h₂.2
  intro k
  rw [fourier_step hv, scaled_fourier hu hf, scaled_fourier hu hd, fourier_step hf]
  ring


theorem scaled_symbol_sq_le (hα : 1 < α) (hu : α ≤ 2) (hδ : 0 < δ) (i : Bool) (k : Mode) :
    (δ ^ (α - 1) * rotated i k * symbol α k) ^ 2 ≤
      1 + (δ * component false k) ^ 2 + (δ * component true k) ^ 2 := by
  have h₁ : |δ ^ (α - 1) * rotated i k * symbol α k| ≤ (δ * freq k) ^ (α - 1) := by
    rw [mul_assoc, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hδ _),
      Real.mul_rpow hδ.le (freq_nonneg _), ← freq_mul_abs_symbol hα]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (rotated_le i k) (abs_nonneg _))
      (Real.rpow_nonneg hδ.le _)
  rw [← sq_abs]
  apply (pow_le_pow_left₀ (abs_nonneg _) h₁ 2).trans
  rcases le_total (δ * freq k) 1 with h | h
  · have ht := Real.rpow_le_rpow (mul_nonneg hδ.le (freq_nonneg _)) h (sub_nonneg.mpr hα.le)
    rw [Real.one_rpow] at ht
    apply (pow_le_pow_left₀ (Real.rpow_nonneg (mul_nonneg hδ.le (freq_nonneg _)) _) ht 2).trans
    nlinarith only [sq_nonneg (δ * component false k), sq_nonneg (δ * component true k)]
  have ht := Real.rpow_le_rpow_of_exponent_le h (show α - 1 ≤ 1 by linarith)
  rw [Real.rpow_one] at ht
  apply (pow_le_pow_left₀ (Real.rpow_nonneg (mul_nonneg hδ.le (freq_nonneg _)) _) ht 2).trans
  rw [mul_pow, freq_sq]
  simp only [component]
  nlinarith

theorem scaled_square (hα : 1 < α) (hu : α ≤ 2) (hδ : 0 < δ) (i : Bool)
    (hf : SmoothPeriodic f) (hA : 0 ≤ A) (h₀ : l2 f ≤ A)
    (hg : ∀ j, l2 (step δ j f) ≤ A) :
    l2 (scaled α δ i f) ≤ 2 * A := by
  have hs := Parseval.parseval (scaled_reg hu hf δ i).1.continuous
  have hx := Parseval.parseval (step_reg hf δ false).1.continuous
  have hy := Parseval.parseval (step_reg hf δ true).1.continuous
  have hz := Parseval.parseval hf.1.continuous
  have hm := hasSum_le (f := fun k => ‖fourier (scaled α δ i f) k‖ ^ 2)
    (by
      intro k
      rw [scaled_fourier hu hf, norm_mul, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, step_sq hf, step_sq hf]
      apply (mul_le_mul_of_nonneg_right (scaled_symbol_sq_le hα hu hδ i k) (sq_nonneg _)).trans_eq
      ring) hs ((hz.add hx).add hy)
  let c := ((2 * π) ^ 2)⁻¹
  have hc : 0 < c := by unfold c; positivity
  change c * mass (scaled α δ i f) ≤ c * mass f + c * mass (step δ false f) +
    c * mass (step δ true f) at hm
  rw [← mul_add, ← mul_add] at hm
  have hle := le_of_mul_le_mul_left hm hc
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, hle.trans ?_⟩
  have h₁ := pow_le_pow_left₀ (l2_nonneg f) h₀ 2
  have h₂ := pow_le_pow_left₀ (l2_nonneg _) (hg false) 2
  have h₃ := pow_le_pow_left₀ (l2_nonneg _) (hg true) 2
  rw [l2_sq] at h₁ h₂ h₃
  nlinarith only [h₁,h₂,h₃,sq_nonneg A]


private theorem rescale_op (hδ : 0 < δ) (α X : ℝ) :
    δ ^ (α - 1) * (X * δ ^ (1 - α)) = X := by
  rw [mul_left_comm, ← Real.rpow_add hδ, show α - 1 + (1 - α) = 0 by ring,
    Real.rpow_zero, mul_one]

private theorem gradient_bound (hδ : 0 < δ) (hg : ∀ j x, |step δ j f x| ≤ A)
    (i : Bool) (x : Point) : δ * |fderiv ℝ f x (axis i)| ≤ A := by
  simpa only [step_apply, abs_mul, abs_of_pos hδ] using hg i x

theorem scaled_bounded (hα : 1 < α) (hu : α < 2) (hδ : 0 < δ) (i : Bool)
    (hf : SmoothPeriodic f) (h₀ : ∀ x, |f x| ≤ A) (hg : ∀ j x, |step δ j f x| ≤ A)
    (x : Point) :
    |scaled α δ i f x| ≤ 12 / (α * (α - 1)) * A := by
  have h := PV.velocity_linf_scale hα hu hδ hf h₀
    (gradient_bound hδ hg false) (gradient_bound hδ hg true) x
  rw [scaled, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hδ _)]
  exact (mul_le_mul_of_nonneg_left ((proj_le i _).trans h)
    (Real.rpow_nonneg hδ.le _)).trans_eq (rescale_op hδ _ _)

theorem scaled_diagonal (hα : 1 < α) (hu : α < 2) (hδ : 0 < δ) (i : Bool)
    (hf : SmoothPeriodic f) (ha : SmoothPeriodic a) (h₀ : ∀ x, |a x| ≤ A)
    (hg : ∀ j x, |step δ j a x| ≤ A) :
    |pair f (scaled α δ i f * a)| ≤ 6 / (α * (α - 1)) * A * mass f := by
  let V := Synthesis.velocity α f
  have hV : Continuous V := (Synthesis.velocity_smooth hu.le hf).continuous
  have hi : IntegrableOn (fun x => (a x * f x) • V x) cell :=
    ((ha.1.continuous.mul hf.1.continuous).smul hV).continuousOn.integrableOn_compact
      Gradient.cell_compact
  have heq : pair f (scaled α δ i f * a) =
      δ ^ (α - 1) * proj i (∫ x in cell, (a x * f x) • V x) := by
    rw [← (proj i).integral_comp_comm hi, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [scaled, Pi.mul_apply, map_smul, smul_eq_mul, V]
    ring
  have h := PV.velocity_skew_scale hα hu hδ ha hf h₀
    (gradient_bound hδ hg false) (gradient_bound hδ hg true)
  rw [heq, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hδ _)]
  apply (mul_le_mul_of_nonneg_left ((proj_le i _).trans h) (Real.rpow_nonneg hδ.le _)).trans_eq
  rw [← mul_assoc, rescale_op hδ]
  rfl

theorem scaled_operator (hα : 1 < α) (hu : α < 2) (hδ : 0 < δ) (i : Bool) :
    Operator δ (opConstant α) (scaled α δ i) where
  reg hf := scaled_reg hu.le hf δ i
  commute hf j := scaled_commute hu.le hf δ i j
  bounded hf hA h₀ hg x := (scaled_bounded hα hu hδ i hf h₀ hg x).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_two) hA)
  square hf hA h₀ hg := (scaled_square hα hu.le hδ i hf hA h₀ hg).trans
    (mul_le_mul_of_nonneg_right (opConstant_ge hα) hA)
  diagonal hf ha hA h₀ hg := by
    apply (scaled_diagonal hα hu hδ i hf ha h₀ hg).trans
    have hx := zero_lt_one.trans hα
    have hy := sub_pos.mpr hα
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((div_le_div_of_nonneg_right (by norm_num : (6:ℝ) ≤ 12)
        (mul_nonneg hx.le hy.le)).trans (le_add_of_nonneg_left zero_le_two))
      hA) (mass_nonneg _)

end GsqgSingular.GlobalEnergy
