/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.RateSum

@[expose] public section

/-!
# Capped Sobolev energies

A cap on the energy multiplier preserves the active-scalar cancellation.
In the ordered triad p ≤ q ≤ r the low block disappears if q is saturated.
Before saturation its weight difference can only decrease. The high block
is estimated using the capped weight of q in both cases.
-/

noncomputable section
namespace GsqgSingular.FirstProfile.Cap

open Galerkin

variable (n : ℕ)

def weight (m : ℕ) (k : Mode) : ℝ := min (hsWeight m k) n

def energy (m : ℕ) (a : Coeff) := ∑' k, weight n m k * ‖a k‖^2

theorem weight_nonneg (m : ℕ) (k : Mode) : 0 ≤ weight n m k :=
  le_min (Triad.weight_nonneg m k) (by positivity)

theorem weight_le (m : ℕ) {p q : Mode} (h : freq p ≤ freq q) : weight n m p ≤ weight n m q :=
  min_le_min_right _ (Triad.weight_le m h)

def cycle (α : ℝ) (m : ℕ) (p q r : Mode) := wedge p q *
  ((weight n m r - weight n m q) * (symbol α p - symbol α q) +
    (weight n m q - weight n m p) * (symbol α r - symbol α q))

theorem cycle_rot (α : ℝ) (m : ℕ) {p q r : Mode} (h : p + q + r = 0) :
    cycle n α m p q r = cycle n α m q r p := by
  unfold cycle
  rw [Triad.wedge_rot h]
  ring

theorem cycle_swap (α : ℝ) (m : ℕ) (p q r : Mode) :
    cycle n α m p q r = cycle n α m q p r := by
  unfold cycle
  rw [wedge_swap p q]
  ring

/-- Positive product differences survive the cap, with the same constant. -/
theorem gap {m : ℕ} {q r : Mode} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x * (hsWeight m r - hsWeight m q) ≤ y * hsWeight m q) :
    x * (weight n m r - weight n m q) ≤ y * weight n m q := by
  unfold weight
  rcases le_total (hsWeight m q) (n:ℝ) with hl | hl
  · rw [min_eq_left hl]
    exact le_trans (mul_le_mul_of_nonneg_left
      (sub_le_sub (min_le_left _ _) le_rfl) hx) h
  · rw [min_eq_right hl]
    exact (mul_nonpos_of_nonneg_of_nonpos hx (sub_nonpos.mpr (min_le_right _ _))).trans
      (by positivity)

theorem low_block {α : ℝ} (hu : α ≤ 2) (m : ℕ) {p q r : Mode} (hp : p ≠ 0)
    (h : p + q + r = 0) (hpq : freq p ≤ freq q) (hqr : freq q ≤ freq r) :
    |wedge p q * ((weight n m r - weight n m q) * (symbol α p - symbol α q))| ≤
      (4^m - 1) * 1 * freq p ^ α * weight n m q := by
  have hd : symbol α p - symbol α q ≤ 1 * freq p ^ (α - 2) := by
    rw [one_mul, ← symbol_eq_freq _ hp]
    apply sub_le_self
    unfold symbol
    split <;> positivity
  have hf := Real.rpow_nonneg (freq_nonneg p) α
  have h4 : 0 ≤ (4 : ℝ)^m - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  rw [← mul_assoc (wedge _ _),abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr (weight_le n m hqr)),
    mul_right_comm]
  apply gap n (by positivity) (by positivity)
  have H := Triad.low_block hu m hp h hpq hqr hd
  rwa [← mul_assoc (wedge _ _),abs_mul,abs_mul,
    abs_of_nonneg (sub_nonneg.mpr (Triad.weight_le m hqr)),mul_right_comm] at H

theorem high_block {α : ℝ} (hu : α ≤ 2) (m : ℕ) {p q r : Mode} (h : p + q + r = 0)
    (hpq : freq p ≤ freq q)
    (hd : |drift α q p| ≤ (2 - α) * freq p ^ α) :
    |wedge p q * ((weight n m q - weight n m p) * (symbol α r - symbol α q))| ≤
      (2 - α) * freq p ^ α * weight n m q := by
  have hr : symbol α r = symbol α (q + p) := by
    rw [eq_neg_of_add_eq_zero_right h, add_comm p q]
    simp only [symbol, neg_eq_zero, Prod.fst_neg, Prod.snd_neg, Int.cast_neg, neg_sq]
  have hh : wedge p q * ((weight n m q - weight n m p) * (symbol α r - symbol α q)) =
      drift α q p * (weight n m q - weight n m p) := by
    rw [hr, drift, wedge_swap q p]
    ring
  have hw := sub_nonneg.mpr (weight_le n m hpq)
  rw [hh, abs_mul, abs_of_nonneg hw]
  exact mul_le_mul hd (sub_le_self _ (weight_nonneg n m p)) hw
    (mul_nonneg (sub_nonneg.mpr hu) (Real.rpow_nonneg (freq_nonneg p) _))

theorem cycle_bound_sorted {α : ℝ} (hα : 1 < α) (hu : α ≤ 2) (m : ℕ)
    {p q r : Mode} (h : p + q + r = 0) (hpq : freq p ≤ freq q) (hqr : freq q ≤ freq r) :
    |cycle n α m p q r| ≤ 4^m * freq p ^ α * weight n m q := by
  by_cases hp : p = 0
  · rw [hp, cycle, wedge_zero_left, zero_mul, abs_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (freq_nonneg _) _))
      (weight_nonneg n m q)
  rw [cycle, mul_add]
  refine (abs_add_le _ _).trans ((add_le_add (low_block n hu m hp h hpq hqr)
    (high_block n hu m h hpq (abs_drift_le hα hu q p))).trans ?_)
  rw [← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (freq_nonneg _) _))
    (weight_nonneg n m q)

theorem least_first {α : ℝ} (hα : 1 < α) (hu : α ≤ 2) (m : ℕ)
    {p q r : Mode} (h : p + q + r = 0) (hpq : freq p ≤ freq q) (hpr : freq p ≤ freq r) :
    |cycle n α m p q r| ≤
      4^m * (freq p ^ α * Real.sqrt (weight n m q) * Real.sqrt (weight n m r)) := by
  have aux (q r : Mode) (he : p + q + r = 0) (h₁ : freq p ≤ freq q) (h₂ : freq q ≤ freq r) :
      |cycle n α m p q r| ≤
        4^m * (freq p ^ α * Real.sqrt (weight n m q) * Real.sqrt (weight n m r)) := by
    have hb : weight n m q ≤ Real.sqrt (weight n m q) * Real.sqrt (weight n m r) := by
      calc
        _ = Real.sqrt (weight n m q) * Real.sqrt (weight n m q) :=
          (Real.mul_self_sqrt (weight_nonneg n _ _)).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (weight_le n _ h₂))
          (Real.sqrt_nonneg _)
    exact (cycle_bound_sorted n hα hu m he h₁ h₂).trans
      ((mul_le_mul_of_nonneg_left hb (mul_nonneg (by positivity)
        (Real.rpow_nonneg (freq_nonneg p) α))).trans_eq (by ring))
  rcases le_total (freq q) (freq r) with hqr | hrq
  · exact aux q r h hpq hqr
  · have he : q + p + r = 0 := by rwa [add_comm q p]
    have he' : p + r + q = 0 := by rwa [add_right_comm]
    rw [cycle_swap n, cycle_rot n α m he]
    exact (aux r q he' hpr hrq).trans_eq (by ring)

/-- Symmetric coefficient bound without a choice of ordering. -/
theorem cycle_bound {α : ℝ} (hα : 1 < α) (hu : α ≤ 2) (m : ℕ)
    {p q r : Mode} (h : p + q + r = 0) :
    |cycle n α m p q r| ≤ 4^m *
      (freq p ^ α * Real.sqrt (weight n m q) * Real.sqrt (weight n m r) +
       freq q ^ α * Real.sqrt (weight n m r) * Real.sqrt (weight n m p) +
       freq r ^ α * Real.sqrt (weight n m p) * Real.sqrt (weight n m q)) := by
  have h' : q + r + p = 0 := by rwa [add_comm _ p, ← add_assoc]
  have h'' : r + p + q = 0 := by rwa [add_assoc, add_comm r]
  have hnonneg (a b c : Mode) :
      0 ≤ freq a ^ α * Real.sqrt (weight n m b) * Real.sqrt (weight n m c) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (freq_nonneg a) α)
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hp := hnonneg p q r
  have hq := hnonneg q r p
  have hr := hnonneg r p q
  have hh : 0 ≤ (4 : ℝ)^m := by positivity
  have cases : (freq p ≤ freq q ∧ freq p ≤ freq r) ∨
      (freq q ≤ freq r ∧ freq q ≤ freq p) ∨ (freq r ≤ freq p ∧ freq r ≤ freq q) := by
    rcases le_total (freq p) (freq q) with hpq | hqp
    · rcases le_total (freq p) (freq r) with hpr | hrp
      · exact .inl ⟨hpq, hpr⟩
      · exact .inr (.inr ⟨hrp, hrp.trans hpq⟩)
    · rcases le_total (freq q) (freq r) with hqr | hrq
      · exact .inr (.inl ⟨hqr, hqp⟩)
      · exact .inr (.inr ⟨hrq.trans hqp, hrq⟩)
  rcases cases with ⟨hpq, hpr⟩ | ⟨hqr, hqp⟩ | ⟨hrp, hrq⟩
  · exact (least_first n hα hu m h hpq hpr).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hq, hr]) hh)
  · rw [cycle_rot n α m h]
    exact (least_first n hα hu m h' hqr hqp).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hp, hr]) hh)
  · rw [cycle_rot n α m h, cycle_rot n α m h']
    exact (least_first n hα hu m h'' hrp hrq).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hp, hq]) hh)

private theorem young_slot (α : ℝ) (m : ℕ) (a : Mode → ℂ) (p q r : Mode) :
    (freq p ^ α * Real.sqrt (weight n m q) * Real.sqrt (weight n m r)) *
      (‖a p‖ * ‖a q‖ * ‖a r‖) ≤
        freq p ^ α * ‖a p‖ * (weight n m q * ‖a q‖^2 + weight n m r * ‖a r‖^2) / 2 := by
  have hy := sq_nonneg (Real.sqrt (weight n m q) * ‖a q‖ - Real.sqrt (weight n m r) * ‖a r‖)
  rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt (weight_nonneg n _ _),
    Real.sq_sqrt (weight_nonneg n _ _)] at hy
  linarith only [mul_nonneg (mul_nonneg (Real.rpow_nonneg (freq_nonneg p) α)
    (norm_nonneg (a p))) hy]

/-- The three low-high pairs have separated nonnegative majorants suitable
for summing on the entire resonance plane, including Galerkin cutoffs. -/
theorem cycle_bound_product {α : ℝ} (hα : 1 < α) (hu : α ≤ 2) (m : ℕ) (a : Mode → ℂ)
    {p q r : Mode} (h : p + q + r = 0) :
    |cycle n α m p q r| * ‖a p‖ * ‖a q‖ * ‖a r‖ ≤ (4^m / 2) *
      (freq p ^ α * ‖a p‖ * (weight n m q * ‖a q‖^2 + weight n m r * ‖a r‖^2) +
       freq q ^ α * ‖a q‖ * (weight n m r * ‖a r‖^2 + weight n m p * ‖a p‖^2) +
       freq r ^ α * ‖a r‖ * (weight n m p * ‖a p‖^2 + weight n m q * ‖a q‖^2)) := by
  have h₀ := mul_le_mul_of_nonneg_right (cycle_bound n hα hu m h)
    (show 0 ≤ ‖a p‖ * ‖a q‖ * ‖a r‖ by positivity)
  have h₁ := add_le_add (add_le_add (young_slot n α m a p q r)
    (young_slot n α m a q r p)) (young_slot n α m a r p q)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (4 : ℝ)^m by positivity)
  linarith only [h₀, h₂]

end GsqgSingular.FirstProfile.Cap
