module

public import GsqgSingular.WeightedStepSource

@[expose] public section

/-! # Cost of removing the time weights in ev:discard

The energy allowance need not be used on either window. For the
jet allowance the factor L⁻⁷⁸ is smaller than the price P L⁻³⁷.
The exponent paid in Q is independent of the cap and lattice.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set WeightedStep

variable {α L P Q S h k D g i r : ℝ} {b c M j : ℕ} {N : ℕ → ℝ}

def discardPower (α : ℝ) (M b c : ℕ) :=
  max b ((max c (40*singularOrder α)) * (M+1) + 1)

theorem discard_early (hL : 1 ≤ L) (hQ : 1 ≤ Q) (hS : 0 ≤ S) (hh : 0 ≤ h)
    (α : ℝ) (M b c : ℕ) :
    Q^b * amplitude (1/L^78) h (-S) ≤ Q^(discardPower α M b c) := by
  have hq := zero_lt_one.trans_le hQ
  have hl := zero_lt_one.trans_le hL
  have hr : 1/L^78 ≤ 1 := (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hL)).trans_eq
    one_div_one
  exact (mul_le_of_le_one_right (pow_nonneg hq.le b)
    ((amplitude_le (by positivity) hh (neg_nonpos.mpr hS)).trans hr)).trans
      (pow_le_pow_right₀ hQ (le_max_left _ _))

theorem discard_late (hL : 1 ≤ L) (hQ : 2 ≤ Q) (hLQ : L ≤ Q) (hP : 1 ≤ P)
    (hh : 0 ≤ h) (hr : r ∈ Icc (-S) 0) (hj : j ≤ M) (α : ℝ) (b c : ℕ) :
    1/L^78 * jetWeight (Q^c) (jetRatio α L) (1/L^78) h S j r ≤
      Q^(discardPower α M b c) * (P/L^37) := by
  let n := max c (40*singularOrder α)
  have hl := zero_lt_one.trans_le hL
  have hq := one_le_two.trans hQ
  have hq₀ := zero_lt_one.trans_le hq
  have h₀ : 0 ≤ 1/L^78 := by positivity
  have h₁ : 1/L^78 ≤ 1 := (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hL)).trans_eq
    one_div_one
  have h₂ : 1/L^78 ≤ P/L^37 := (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ hL (by decide : 37 ≤ 78))).trans
      (div_le_div_of_nonneg_right hP (by positivity))
  have hη : (jetRatio α L)⁻¹ ≤ Q^n := by
    rw [jetRatio,one_div,inv_pow,inv_inv,← pow_mul]
    exact (pow_le_pow_left₀ hl.le hLQ _).trans (pow_le_pow_right₀ hq (le_max_right _ _))
  have hpow {x y : ℝ} (hx : 0 ≤ x) (hp : x ≤ Q^n) (hy : y ≤ 1) :
      x^(j+1)*y ≤ Q^(n*(M+1)) := by
    rw [pow_mul]
    exact (mul_le_of_le_one_right (pow_nonneg hx _) hy).trans
      ((pow_le_pow_left₀ hx hp _).trans (pow_le_pow_right₀ (one_le_pow₀ hq)
        (Nat.succ_le_succ hj)))
  have ha := hpow (pow_nonneg hq₀.le c) (pow_le_pow_right₀ hq (le_max_left _ _))
    ((amplitude_le h₀ hh (hr.1.trans hr.2)).trans h₁)
  have hb := hpow (inv_nonneg.mpr (jetRatio_bounds hL α).1.le) hη
    ((amplitude_le h₀ hh hr.2).trans h₁)
  rw [jetWeight,activeAmplitude,ite_eq_right (not_lt.mpr hr.1),mul_comm (1/L^78)]
  refine mul_le_mul ((add_le_add ha hb).trans ?_) h₂ h₀ (by positivity)
  rw [← two_mul]
  exact (mul_le_mul_of_nonneg_right hQ (by positivity : 0 ≤ Q^(n*(M+1)))).trans
    (by rw [← pow_succ']; exact pow_le_pow_right₀ hq (le_max_right _ _))

theorem price_parts (hL : 0 < L) (hP : 0 ≤ P) (hD : 1 ≤ D)
    (hg : 0 ≤ g) (hi : 0 ≤ i) (hn : ∀ j ≤ M, 0 ≤ N j) (k : ℝ) :
    i ≤ price M L P D k g i N ∧
    P/L^37 * (∑ j ∈ Finset.range (M+1), N j) ≤ price M L P D k g i N := by
  have hs := Finset.sum_nonneg (s := Finset.range (M+1)) (f := N)
    (fun j hj => hn j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  have h₁ := mul_nonneg (rate_nonneg hL k) hg
  have h₂ : 0 ≤ P/L^37 * ∑ j ∈ Finset.range (M+1), N j := by positivity
  have h₃ := le_mul_of_one_le_left hi hD
  exact ⟨h₃.trans (le_add_of_nonneg_left (add_nonneg h₁ h₂)),
    (le_add_of_nonneg_left h₁).trans (le_add_of_nonneg_right (hi.trans h₃))⟩

end GsqgSingular.Propagator
