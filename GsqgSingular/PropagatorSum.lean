module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Summing the weighted estimates in ev:linn and ev:thin

The frequency set of the principal modes is independent of the
exterior parameters. All bounds are pointwise before integration.
The final measure can therefore include atoms or be a lattice
counting measure.
-/

noncomputable section
namespace GsqgSingular.Propagator

open MeasureTheory Finset

variable {L k P μ S W V a aI C D U : ℝ} {M : ℕ} {J A : ℕ → ℝ}

/-- Weight ϖ of the energy component in ev:norm. -/
def energyDiscount (L k : ℝ) :=
  if abs (|k| - 1) ≤ 1 / L^40 then 1 / L^5 else 1

/-- The cost 𝔠 in ev:short, with μ = L⁻⁴⁰ and the optional
extra divisor P on the high-frequency branch. -/
def linearCost (L P k : ℝ) :=
  if abs (|k| - 1) ≤ 1 / L^40 then L^82 else
    if |k| ≤ 7/2 then L^61 else P * L^41

def energyRate (L k : ℝ) :=
  if abs (|k| - 1) ≤ 1 / L^40 then 1 / L else 1 / L^17

theorem discount_bounds (hL : 1 ≤ L) (k : ℝ) :
    1 / L^5 ≤ energyDiscount L k ∧ energyDiscount L k ≤ 1 := by
  have h : 1 / L^5 ≤ 1 := (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hL)).trans_eq
    one_div_one
  unfold energyDiscount
  split
  · exact ⟨le_rfl,h⟩
  · exact ⟨h,le_rfl⟩

/-- The two energy coefficients are unchanged for P ≤ L^20. -/
theorem weighted_linearCost (hL : 1 ≤ L) (hp : P ≤ L^20) (k : ℝ) :
    energyDiscount L k * linearCost L P k * (1/L^78) ≤ energyRate L k := by
  have hL₀ := zero_lt_one.trans_le hL
  unfold energyDiscount linearCost energyRate
  split
  · exact le_of_eq (by field_simp)
  rw [one_mul]
  split
  · exact le_of_eq (by field_simp)
  calc
    _ ≤ L^20 * L^41 * (1/L^78) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hp (by positivity)) (by positivity)
    _ = _ := by field_simp

theorem jet_sum_small (hL : 2 ≤ L) (hM : (M:ℝ) + 1 ≤ L) (k : ℝ) :
    ((M:ℝ) + 1) * (1 / L^40) ≤ 1/2 ∧
    ((M:ℝ) + 1) * (1 / L^40) ≤ energyDiscount L k := by
  have hL₁ : 1 ≤ L := by linarith
  have hL₀ := zero_lt_one.trans_le hL₁
  have h : ((M:ℝ) + 1) * (1 / L^40) ≤ 1 / L^5 := by
    calc
      _ ≤ L * (1 / L^40) := mul_le_mul_of_nonneg_right hM (by positivity)
      _ = 1 / L^39 := by field_simp
      _ ≤ _ := one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ hL₁ (by decide : 5 ≤ 39))
  have h₂ : 2 ≤ L^5 :=
    hL.trans (by simpa only [pow_one] using pow_le_pow_right₀ hL₁ (by decide : 1 ≤ 5))
  exact ⟨h.trans (one_div_le_one_div_of_le (by norm_num) h₂),h.trans (discount_bounds hL₁ k).1⟩

/-- Summing the triangular recurrence only uses the total number of
vertical derivatives. There is no iteration of the loss coefficient. -/
theorem jet_sum_le (hμ : 0 ≤ μ) (hV : 0 ≤ V)
    (hJ : ∀ j ≤ M, 0 ≤ J j) (hsmall : ((M:ℝ)+1) * μ ≤ 1/2)
    (hW : ((M:ℝ)+1) * μ ≤ W)
    (hj : ∀ j ≤ M, J j ≤ μ * (V + ∑ i ∈ range j, J i) + C * A j + D) :
    W * V + ∑ j ∈ range (M+1), J j ≤
      3 * W * V + 2 * C * (∑ j ∈ range (M+1), A j) + 2 * ((M:ℝ)+1) * D := by
  have hn (j : ℕ) (hj' : j ∈ range (M+1)) : 0 ≤ J j :=
    hJ j (Nat.lt_succ_iff.mp (mem_range.mp hj'))
  have h₀ := sum_nonneg hn
  have h₁ (j : ℕ) (h : j ∈ range (M+1)) :
      J j ≤ μ * (V + ∑ i ∈ range (M+1), J i) + C * A j + D := by
    have hlt := mem_range.mp h
    have hs := sum_le_sum_of_subset_of_nonneg (range_mono hlt.le)
      (fun i hi _ => hn i hi)
    exact (hj j (Nat.lt_succ_iff.mp hlt)).trans
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hs) hμ)
        le_rfl) le_rfl)
  have h₂ := sum_le_sum h₁
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
    ← mul_sum] at h₂
  linarith only [h₂,mul_le_mul_of_nonneg_right hW hV,mul_le_mul_of_nonneg_right hsmall h₀]

/-- Identification with the low-frequency spectral constants. -/
theorem linearCost_low (hL : 0 < L) (P : ℝ) (hk : |k| ≤ 7/2) :
    linearCost L P k = if abs (|k| - 1) ≤ 1 / L^40 then (L / (1/L^40))^2
      else L / (1/L^40) / Real.sqrt (1/L^40) := by
  unfold linearCost
  rw [ite_eq_left hk]
  split
  · field_simp
  · have he : 1/L^40 = (1/L^20)^2 := by field_simp
    rw [he,Real.sqrt_sq (by positivity)]
    field_simp

theorem linearCost_high (hL : 1 ≤ L) (P : ℝ) (hk : 7/2 < |k|) :
    linearCost L P k = P * L^41 := by
  have hμ : 1 / L^40 ≤ 1 := (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hL)).trans_eq
    one_div_one
  have he : ¬ abs (|k|-1) ≤ 1 / L^40 := by linarith [le_abs_self (|k|-1)]
  rw [linearCost,ite_eq_right he,ite_eq_right hk.not_ge]

/-- The pointwise hypotheses ev:lv and ev:lj after inserting r₀ = L⁻⁷⁸,
μ = L⁻⁴⁰. Here D is the common early loss Q^C₈. -/
structure LinearEstimates (M : ℕ) (L P S C D k a aI V : ℝ) (A J : ℕ → ℝ) : Prop where
  source : 0 ≤ a ∧ 0 ≤ aI ∧ ∀ j ≤ M, 0 ≤ A j
  output : 0 ≤ V ∧ ∀ j ≤ M, 0 ≤ J j
  energy : V ≤ C * linearCost L P k * (1/L^78) * a + D * aI
  jet : ∀ j ≤ M, J j ≤ (1/L^40) * (V + ∑ i ∈ range j, J i) +
    C * P * S * (1/L^78) * A j + D * aI

/-- The integrand in the estimate for the full path norm. -/
def linearAllowance (M : ℕ) (L P C D U k a aI : ℝ) (A : ℕ → ℝ) :=
  3 * C * energyRate L k * a + (2 * C * U * P / L^37) * (∑ j ∈ range (M+1), A j)
    + (3 + 2 * ((M:ℝ)+1)) * D * aI

theorem LinearEstimates.bound (h : LinearEstimates M L P S C D k a aI V A J)
    (hL : 2 ≤ L) (hM : (M:ℝ)+1 ≤ L) (hP : 0 ≤ P) (hp : P ≤ L^20)
    (hS : S ≤ U * L^41) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    0 ≤ energyDiscount L k * V + ∑ j ∈ range (M+1), J j ∧
    energyDiscount L k * V + ∑ j ∈ range (M+1), J j ≤ linearAllowance M L P C D U k a aI A := by
  have hL₁ : 1 ≤ L := by linarith
  have hL₀ := zero_lt_one.trans_le hL₁
  obtain ⟨hlo,hhi⟩ := discount_bounds hL₁ k
  have hW : 0 ≤ energyDiscount L k := le_trans (by positivity) hlo
  obtain ⟨ha,haI,hA⟩ := h.source
  obtain ⟨hV,hJ⟩ := h.output
  have hv : energyDiscount L k * V ≤ C * energyRate L k * a + D * aI := by
    refine (mul_le_mul_of_nonneg_left h.energy hW).trans ?_
    rw [mul_add]
    apply add_le_add _ (mul_le_of_le_one_left (mul_nonneg hD haI) hhi)
    convert mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (weighted_linearCost hL₁ hp k) hC) ha using 1
    ring
  have hcost : C * P * S * (1/L^78) ≤ C * U * P / L^37 := by
    calc
      _ ≤ C * P * (U * L^41) * (1/L^78) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hS (by positivity)) (by positivity)
      _ = _ := by field_simp
  have h₀ := sum_nonneg (s := range (M+1)) (f := A)
    (fun j hj => hA j (Nat.lt_succ_iff.mp (mem_range.mp hj)))
  obtain ⟨hsmall,hW'⟩ := jet_sum_small hL hM k
  have hsum := jet_sum_le (by positivity : 0 ≤ 1/L^40) hV hJ hsmall hW' h.jet
  refine ⟨add_nonneg (mul_nonneg hW hV) (sum_nonneg
    (fun j hj => hJ j (Nat.lt_succ_iff.mp (mem_range.mp hj)))),?_⟩
  unfold linearAllowance
  rw [show 2 * C * U * P / L^37 = 2 * (C * U * P / L^37) by ring]
  linarith only [hsum,hv,mul_le_mul_of_nonneg_right hcost h₀]

/-- Full measure-level passage from the individual pointwise estimates
to ev:linn. Integrability of the output is a conclusion. -/
theorem ev_linn {ν : Measure ℝ} {v g i₀ : ℝ → ℝ} {f N : ℝ → ℕ → ℝ}
    (hL : 2 ≤ L) (hM : (M:ℝ)+1 ≤ L) (hP : 0 ≤ P) (hp : P ≤ L^20)
    (hS : S ≤ U * L^41) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (h : ∀ᵐ k ∂ν, LinearEstimates M L P S C D k (g k) (i₀ k) (v k) (N k) (f k))
    (houtput : AEStronglyMeasurable
      (fun k => energyDiscount L k * v k + ∑ j ∈ range (M+1), f k j) ν)
    (hinput : Integrable (fun k => linearAllowance M L P C D U k (g k) (i₀ k) (N k)) ν) :
    Integrable (fun k => energyDiscount L k * v k + ∑ j ∈ range (M+1), f k j) ν ∧
    (∫ k, energyDiscount L k * v k + ∑ j ∈ range (M+1), f k j ∂ν) ≤
      ∫ k, linearAllowance M L P C D U k (g k) (i₀ k) (N k) ∂ν := by
  have hi : Integrable (fun k => energyDiscount L k * v k + ∑ j ∈ range (M+1), f k j) ν := by
    apply Integrable.mono' hinput houtput
    filter_upwards [h] with k hk
    obtain ⟨h₀,h₁⟩ := hk.bound hL hM hP hp hS hC hD
    rw [Real.norm_of_nonneg h₀]
    exact h₁
  refine ⟨hi,integral_mono_ae hi hinput ?_⟩
  filter_upwards [h] with k hk
  exact (hk.bound hL hM hP hp hS hC hD).2

end GsqgSingular.Propagator
