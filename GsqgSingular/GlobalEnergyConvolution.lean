/- Jianuo Xu, CC BY 4.0. -/
module
public import GsqgSingular.GlobalEnergyVelocity
public import GsqgSingular.GlobalEnergyJumps

@[expose] public section

/-!
# Integrable corrections to the physical velocity

All convolution integrals are on the plane with the scalar lifted
periodically. In particular the distant translates are included.
An L¹ correction of the scaled operator costs its L¹ norm in each of
the three operator estimates.
-/

noncomputable section
open MeasureTheory Set
open scoped ContDiff Real ComplexConjugate
namespace GsqgSingular.GlobalEnergy
open LocalComparison

variable {δ C B : ℝ} {D T : Field → Field} {f g k : Field}

theorem Operator.mono (h : Operator δ C D) (hc : C ≤ B) : Operator δ B D where
  reg := h.reg
  commute := h.commute
  bounded hf hA h₀ hg x := (h.bounded hf hA h₀ hg x).trans
    (mul_le_mul_of_nonneg_right hc hA)
  square hf hA h₀ hg := (h.square hf hA h₀ hg).trans (mul_le_mul_of_nonneg_right hc hA)
  diagonal hf ha hA h₀ hg := (h.diagonal hf ha hA h₀ hg).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hA) (mass_nonneg _))

theorem l2_sub (hf : SmoothPeriodic f) (hg : SmoothPeriodic g) :
    l2 (f - g) ≤ l2 f + l2 g := by
  apply le_of_sq_le_sq _ (add_nonneg (l2_nonneg _) (l2_nonneg _))
  rw [l2_sq, mass_sub hf hg, add_sq, l2_sq, l2_sq]
  linarith only [(abs_le.mp (pair_le hf hg)).1]

theorem Operator.sub (h : Operator δ C D) (ht : Operator δ B T) :
    Operator δ (C+B) (fun f => D f - T f) where
  reg hf := sub_reg (h.reg hf) (ht.reg hf)
  commute hf i := by
    have hm := jet_sub (h.reg hf) (ht.reg hf) δ [i]
    simp only [jet, h.commute hf, ht.commute hf] at hm
    exact hm
  bounded hf hA h₀ hg x := by
    rw [Pi.sub_apply, add_mul]
    exact (abs_sub _ _).trans (add_le_add (h.bounded hf hA h₀ hg x)
      (ht.bounded hf hA h₀ hg x))
  square hf hA h₀ hg := by
    rw [add_mul]
    exact (l2_sub (h.reg hf) (ht.reg hf)).trans
      (add_le_add (h.square hf hA h₀ hg) (ht.square hf hA h₀ hg))
  diagonal hf ha hA h₀ hg := by
    rw [sub_mul, pair_sub hf (mul_reg (h.reg hf) ha) (mul_reg (ht.reg hf) ha),
      add_mul, add_mul]
    exact (abs_sub _ _).trans (add_le_add (h.diagonal hf ha hA h₀ hg)
      (ht.diagonal hf ha hA h₀ hg))

namespace Tail
open Synthesis

def l1 (k : Field) : ℝ := ∫ z, |k z|

def apply (k f : Field) : Field := fun x => ∫ z, k z * f (x-z)

def multiplier (k : Field) (n : Mode) : ℂ := ∫ z, (k z : ℂ) * Shift.phase n z

def product (k f : Field) (n : Mode) : ℂ := multiplier k n * fourier f n

theorem l1_nonneg (k : Field) : 0 ≤ l1 k := integral_nonneg (fun _ => abs_nonneg _)

theorem phase_norm (n : Mode) (z : Point) : ‖Shift.phase n z‖ = 1 := by
  simpa only [basis_eq, neg_neg] using basis_norm (-n) z

theorem multiplier_bound (k : Field) (n : Mode) : ‖multiplier k n‖ ≤ l1 k := by
  unfold multiplier l1
  apply (norm_integral_le_integral_norm _).trans_eq
  simp only [norm_mul, phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem multiplier_integrable (hk : Integrable k) (n : Mode) :
    Integrable (fun z => (k z : ℂ) * Shift.phase n z) := by
  apply hk.abs.mono'
    ((hk.ofReal.aestronglyMeasurable).mul (Shift.continuous_phase _).aestronglyMeasurable)
  filter_upwards with z
  change ‖(k z : ℂ) * Shift.phase n z‖ ≤ |k z|
  simp only [norm_mul, phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, le_refl]

theorem product_symmetric (k f : Field) : Symmetric (product k f) := by
  intro n
  have hc (z : Point) : conj (Shift.phase n z) = Shift.phase (-n) z := by
    simpa only [basis_eq, neg_neg] using conj_basis (-n) z
  simp only [product, multiplier, map_mul, fourier_symmetric f n, ← integral_conj,
    Complex.conj_ofReal, hc]

theorem product_moments (k : Field) (hf : SmoothPeriodic f) : Moments (product k f) := by
  intro n
  refine ((moments hf n).mul_left (l1 k)).of_nonneg_of_le
    (fun m => mul_nonneg (pow_nonneg (weight_pos m).le n) (norm_nonneg _)) ?_
  intro m
  rw [product, norm_mul, mul_left_comm (l1 k)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (multiplier_bound k m) (norm_nonneg _))
    (pow_nonneg (weight_pos m).le n)


theorem synthesize (hk : Integrable k) (hf : SmoothPeriodic f) :
    apply k f = realSeries (product k f) := by
  funext x
  let F (n : Mode) (z : Point) := (fourier f n * basis n x) * ((k z : ℂ) * Shift.phase n z)
  have hi (n : Mode) : Integrable (F n) := (multiplier_integrable hk n).const_mul _
  have hnorm (n : Mode) (z : Point) : ‖F n z‖ = ‖fourier f n‖ * |k z| := by
    simp only [F, norm_mul, basis_norm, phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hs : Summable (fun n => ∫ z, ‖F n z‖) := by
    simp_rw [hnorm, integral_const_mul]
    exact (moments hf).summable.mul_right _
  have ht (z : Point) : (∑' n, F n z) = ((k z * f (x-z) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul]
    refine HasSum.tsum_eq (((PV.inversion_hasSum hf (x-z)).mul_left (k z : ℂ)).congr_fun ?_)
    intro n
    rw [PV.basis_sub]
    unfold F
    ring
  apply Complex.ofReal_injective
  rw [apply, ← integral_complex_ofReal, realSeries_eq (product_symmetric k f)]
  simp_rw [← ht]
  rw [← integral_tsum_of_summable_integral_norm hi hs]
  apply tsum_congr
  intro n
  rw [show (∫ z, F n z) = fourier f n * basis n x * multiplier k n from integral_const_mul _ _]
  unfold product
  ring

theorem reg (hk : Integrable k) (hf : SmoothPeriodic f) : SmoothPeriodic (apply k f) := by
  rw [synthesize hk hf]
  exact ⟨realSeries_smooth (product_moments k hf), realSeries_periodic _⟩

theorem coeff (hk : Integrable k) (hf : SmoothPeriodic f) (n : Mode) :
    fourier (apply k f) n = multiplier k n * fourier f n := by
  rw [synthesize hk hf]
  exact coefficient (product_symmetric k f) (product_moments k hf).summable n

theorem commute (hk : Integrable k) (hf : SmoothPeriodic f) (δ : ℝ) (i : Bool) :
    step δ i (apply k f) = apply k (step δ i f) := by
  have hg := reg hk hf
  have hs := step_reg hf δ i
  have h₁ := step_reg hg δ i
  have h₂ := reg hk hs
  apply FourierUnique.fourier_injective h₁.1.continuous h₂.1.continuous h₁.2 h₂.2
  intro n
  rw [fourier_step hg, coeff hk hf, coeff hk hs, fourier_step hf]
  ring

theorem l2_le (hk : Integrable k) (hf : SmoothPeriodic f) :
    l2 (apply k f) ≤ l1 k * l2 f := by
  have h₁ := Parseval.parseval (reg hk hf).1.continuous
  have h₂ := (Parseval.parseval hf.1.continuous).mul_left (l1 k ^ 2)
  have h := hasSum_le (by
    intro n
    rw [coeff hk hf, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (multiplier_bound k n) _) (sq_nonneg _)) h₁ h₂
  apply le_of_sq_le_sq _ (mul_nonneg (l1_nonneg _) (l2_nonneg _))
  rw [mul_pow, l2_sq, l2_sq]
  rw [mul_left_comm (l1 k ^ 2)] at h
  exact le_of_mul_le_mul_left h (show 0 < ((2*π)^2)⁻¹ by positivity)

theorem integrable_bound (hk : Integrable k) (hf : SmoothPeriodic f) {A : ℝ}
    (h : ∀ x, |f x| ≤ A) (x : Point) : Integrable (fun z => k z * f (x-z)) := by
  apply (hk.abs.mul_const A).mono' (hk.aestronglyMeasurable.mul
    (hf.1.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
  filter_upwards with z
  change ‖k z * f (x-z)‖ ≤ |k z| * A
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)

theorem bounded (hk : Integrable k) (hf : SmoothPeriodic f) {A : ℝ}
    (h : ∀ x, |f x| ≤ A) (x : Point) :
    |apply k f x| ≤ l1 k * A := by
  rw [← Real.norm_eq_abs, apply, l1, ← integral_mul_const]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono (integrable_bound hk hf h x).norm (hk.abs.mul_const A)
  intro z
  change ‖k z * f (x-z)‖ ≤ |k z| * A
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)

theorem operator (hk : Integrable k) (δ : ℝ) :
    Operator δ (l1 k) (apply k) where
  reg := reg hk
  commute hf i := commute hk hf δ i
  bounded hf _ h _ x := bounded hk hf h x
  square hf _ h _ := (l2_le hk hf).trans (mul_le_mul_of_nonneg_left h (l1_nonneg _))
  diagonal hf ha hA h _ := by
    rw [mul_comm (apply k _)]
    apply (triple_le hf ha (reg hk hf) hA (fun x _ => h x)).trans
    apply (mul_le_mul_of_nonneg_left (l2_le hk hf)
      (mul_nonneg hA (l2_nonneg _))).trans_eq
    rw [← l2_sq]
    ring

end Tail
end GsqgSingular.GlobalEnergy
