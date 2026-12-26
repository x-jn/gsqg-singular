/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothPlancherel

@[expose] public section

/-!
# Fourier moments of localized potentials

A negative power in the input moment is allowed. Frequencies of
absolute value below one are controlled by the Fourier supremum.
-/

noncomputable section
open Set MeasureTheory Filter Real
open scoped FourierTransform ContDiff
namespace GsqgSingular.Band.Smooth

variable {q r C D k : ℝ} {f : ℝ → ℂ}

structure Moment (f : ℝ → ℂ) (r C : ℝ) : Prop where
  integrable : Integrable f
  zero : Decays f 0 C
  finite : Integrable (fun z => W r z * ‖𝓕 f z‖)
  bound : (∫ z, W r z * ‖𝓕 f z‖) ≤ C

theorem Moment.nonneg (h : Moment f r C) : 0 ≤ C := h.zero.nonneg

theorem Moment.initial (hr : r < -(1:ℝ)/2) (hf : Integrable f) (h₂ : MemLp f 2)
    (hC₁ : (∫ z, ‖f z‖) ≤ C) (hC₂ : ‖h₂.toLp f‖ ≤ C) :
    Moment f r (startCost r hr * C) := by
  obtain ⟨hi,hb⟩ := weighted_initial hr hf h₂
  have hC := (norm_nonneg _).trans hC₂
  unfold startCost
  rw [add_mul,one_mul]
  exact ⟨hf, Decays.base (hC₁.trans (le_add_of_nonneg_right (by positivity))),hi,
    hb.trans ((mul_le_mul_of_nonneg_left hC₂ (norm_nonneg _)).trans
      (le_add_of_nonneg_left hC))⟩

theorem W_split_signed (r x y : ℝ) : W r x ≤ W |r| y * W r (x-y) := by
  rcases le_total 0 r with h|h
  · rw [abs_of_nonneg h]
    exact W_split h _ _
  have ha : W (-r) (x-y) ≤ W (-r) y * W (-r) x := by
    simpa [W] using W_split (neg_nonneg.mpr h) (x-y) (-y)
  rw [abs_of_nonpos h,show W r x = (W (-r) x)⁻¹ by unfold W; rw [rpow_neg (by positivity),inv_inv],
    show W r (x-y) = (W (-r) (x-y))⁻¹ by unfold W; rw [rpow_neg (by positivity),inv_inv],
    ← div_eq_mul_inv,le_div_iff₀ (W_pos _ _),inv_mul_le_iff₀ (W_pos _ _),mul_comm]
  exact ha

theorem W_low (r q x : ℝ) : W r x * low q x ≤ 2^|r| * low q x := by
  by_cases hx : x ∈ Icc (-1:ℝ) 1
  · apply mul_le_mul_of_nonneg_right _ (low_nonneg _ _)
    exact (W_mono (le_abs_self r) x).trans (rpow_le_rpow (by positivity)
      (by linarith [abs_le.mpr hx]) (abs_nonneg _))
  simp [low,hx]

def spectralBound (q r C : ℝ) (f : ℝ → ℂ) (x : ℝ) :=
  (2:ℝ)^(1-q) * (W r x * ‖𝓕 f x‖ + 2^|r| * C * low q x)

def symbolCost (q r : ℝ) := (2:ℝ)^(1-q) * (1 + 2^|r| * ∫ x, low q x)

theorem symbolCost_nonneg (q r : ℝ) : 0 ≤ symbolCost q r := by
  have h₁ : 0 ≤ ∫ x, low q x := integral_nonneg (low_nonneg q)
  unfold symbolCost
  positivity

theorem spectralBound_nonneg (hC : 0 ≤ C) (q r : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    0 ≤ spectralBound q r C f x := by
  have := low_nonneg q x
  have := W_pos r x
  unfold spectralBound
  positivity

theorem Moment.spectralBound_integrable (h : Moment f r C) (hq : q ∈ Ioo (0:ℝ) 1) :
    Integrable (spectralBound q r C f) :=
  (h.finite.add ((low_integrable hq).const_mul (2^|r| * C))).const_mul (2^(1-q))

theorem Moment.spectralBound_mass (h : Moment f r C) (hq : q ∈ Ioo (0:ℝ) 1) :
    (∫ x, spectralBound q r C f x) ≤ symbolCost q r * C := by
  unfold spectralBound symbolCost
  rw [integral_const_mul,integral_add h.finite
    ((low_integrable hq).const_mul (2^|r| * C)),integral_const_mul,
    mul_assoc ((2:ℝ)^(1-q)) (1 + _) C,add_mul,one_mul,
    mul_right_comm (2^|r|) _ C]
  exact mul_le_mul_of_nonneg_left (add_le_add h.bound le_rfl) (by positivity)

theorem Moment.spectral (h : Moment f r C) (hq : q ∈ Ioo (0:ℝ) 1) (hk : 0 < k)
    {x : ℝ} (hx : x ≠ 0) :
    W (r+(1-q)) x * ‖𝓕 (potential q k f) x‖ ≤ spectralBound q r C f x := by
  have hw := W_pos r x
  have hc := h.zero.bound x
  rw [W_zero,one_mul] at hc
  rw [W_add,fourier_potential hq hk h.integrable,norm_mul]
  calc
    _ = (W r x * ‖𝓕 f x‖) *
        (W (1-q) x * ‖(Riesz.multiplier q k (2*π*x):ℂ)‖) := by ring
    _ ≤ (W r x * ‖𝓕 f x‖) * (2^(1-q)*(1+low q x)) :=
      mul_le_mul_of_nonneg_left (symbol_bound hq hk hx) (by positivity)
    _ = 2^(1-q) * (W r x * ‖𝓕 f x‖ + W r x * low q x * ‖𝓕 f x‖) := by ring
    _ ≤ _ := by
      unfold spectralBound
      rw [mul_right_comm (2^|r|) C (low q x)]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul (W_low _ _ _) hc (norm_nonneg _) (mul_nonneg (by positivity)
          (low_nonneg _ _)))) (by positivity)

end GsqgSingular.Band.Smooth
