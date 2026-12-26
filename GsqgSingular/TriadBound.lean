module

public import GsqgSingular.Symbol
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Sobolev energy cancellation on resonant triads

The two contributions to the symmetrised nonlinearity are treated separately.
The energy weight difference absorbs the large input frequency of the first
one. The second one has a difference of symbols, exactly the same difference
as in the transport stability estimate.
-/

noncomputable section
namespace GsqgSingular

namespace Triad

/-- For 0 ≤ x ≤ y ≤ z ≤ x+y, the high weights agree up to relative error
at most (4^m − 1) x/y. The multiplied form also covers y = 0. -/
theorem weight_gap (m : ℕ) {x y z : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hyz : y ≤ z) (hz : z ≤ x + y) :
    y * ((1 + z^2)^m - (1 + y^2)^m) ≤ (4^m - 1) * x * (1 + y^2)^m := by
  have hy := hx.trans hxy
  have hz₀ := hy.trans hyz
  have h2 : z ≤ 2 * y := by linarith
  let A := 1 + z^2
  let B := 1 + y^2
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hAB : A ≤ 4 * B := by
    unfold A B
    nlinarith [pow_le_pow_left₀ hz₀ h2 2]
  have hgap : y * (A - B) ≤ 3 * x * B := by
    calc
      y * (A - B) = y * ((z - y) * (z + y)) := by unfold A B; ring
      _ ≤ y * (x * (3 * y)) := by
        apply mul_le_mul_of_nonneg_left _ hy
        exact mul_le_mul (by linarith) (by linarith) (by linarith) hx
      _ ≤ 3 * x * B := by unfold B; linarith
  change y * (A^m - B^m) ≤ (4^m - 1) * x * B^m
  induction m with
  | zero => simp
  | succ m ih =>
    have h4 : 0 ≤ (4 : ℝ)^m - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    calc
      y * (A^(m+1) - B^(m+1)) =
          A * (y * (A^m - B^m)) + (y * (A - B)) * B^m := by
            rw [pow_succ, pow_succ]; ring
      _ ≤ (4 * B) * ((4^m - 1) * x * B^m) + (3 * x * B) * B^m :=
        add_le_add (le_trans (mul_le_mul_of_nonneg_left ih hA)
          (mul_le_mul_of_nonneg_right hAB (by positivity)))
          (mul_le_mul_of_nonneg_right hgap (pow_nonneg hB _))
      _ = _ := by rw [pow_succ, pow_succ]; ring

/-- Estimate the low symbol difference with the endpoint factor retained. -/
theorem rpow_gap_log {x y α : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    x ^ (α - 2) - y ^ (α - 2) ≤
      (2 - α) * Real.log (y / x) * x ^ (α - 2) := by
  have hy := hx.trans_le hxy
  have hxp := Real.rpow_pos_of_pos hx (α - 2)
  have hyp := Real.rpow_pos_of_pos hy (α - 2)
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hxp hyp)
  rw [Real.log_div hxp.ne' hyp.ne', Real.log_rpow hx, Real.log_rpow hy, inv_div] at h
  rw [Real.log_div hy.ne' hx.ne']
  have hh := mul_le_mul_of_nonneg_right h hxp.le
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hxp.ne'] at hh
  linarith

theorem weight_nonneg (m : ℕ) (p : Mode) : 0 ≤ hsWeight m p := by
  unfold hsWeight; positivity

theorem weight_le (m : ℕ) {p q : Mode} (h : freq p ≤ freq q) :
    hsWeight m p ≤ hsWeight m q :=
  pow_le_pow_left₀ (by positivity)
    (add_le_add_right (pow_le_pow_left₀ (freq_nonneg _) h 2) _) _

theorem wedge_rot {p q r : Mode} (h : p + q + r = 0) :
    wedge q r = wedge p q := by
  have hh := congrArg (wedge q) h
  rw [wedge_add_right, wedge_add_right, wedge_self, add_zero, wedge_zero_right,
    wedge_swap q p] at hh
  linarith only [hh]

theorem cycle_rot (α : ℝ) (m : ℕ) {p q r : Mode} (h : p + q + r = 0) :
    cycle α m p q r = cycle α m q r p := by
  unfold cycle
  rw [wedge_rot h]
  ring

theorem cycle_swap (α : ℝ) (m : ℕ) (p q r : Mode) :
    cycle α m p q r = cycle α m q p r := by
  unfold cycle
  rw [wedge_swap p q]
  ring

theorem low_block {α d : ℝ} (hu : α ≤ 2) (m : ℕ) {p q r : Mode} (hp : p ≠ 0)
    (h : p + q + r = 0) (hpq : freq p ≤ freq q) (hqr : freq q ≤ freq r)
    (hd : symbol α p - symbol α q ≤ d * freq p ^ (α - 2)) :
    |wedge p q * ((hsWeight m r - hsWeight m q) * (symbol α p - symbol α q))| ≤
      (4^m - 1) * d * freq p ^ α * hsWeight m q := by
  have hx := freq_pos hp
  have hq : q ≠ 0 := by
    intro hq
    have hy := hx.trans_le hpq
    rw [hq, freq_zero] at hy
    exact (lt_irrefl _) hy
  have hs : 0 ≤ symbol α p - symbol α q := by
    rw [symbol_eq_freq α hp, symbol_eq_freq α hq]
    exact sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hx hpq (sub_nonpos.mpr hu))
  have hw := sub_nonneg.mpr (weight_le m hqr)
  have hgap : freq q * (hsWeight m r - hsWeight m q) ≤
      (4^m - 1) * freq p * hsWeight m q := by
    apply weight_gap m hx.le hpq hqr
    rw [eq_neg_of_add_eq_zero_right h, freq_neg]
    exact freq_add_le _ _
  have h4 : 0 ≤ (4 : ℝ)^m - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have hpow : freq p ^ 2 * freq p ^ (α - 2) = freq p ^ α := by
    rw [← Real.rpow_two, ← Real.rpow_add hx, add_sub_cancel]
  rw [abs_mul, abs_mul, abs_of_nonneg hw, abs_of_nonneg hs]
  calc
    _ ≤ (freq p * freq q) * ((hsWeight m r - hsWeight m q) * (symbol α p - symbol α q)) :=
      mul_le_mul_of_nonneg_right (abs_wedge_le p q) (mul_nonneg hw hs)
    _ = freq p * ((freq q * (hsWeight m r - hsWeight m q)) * (symbol α p - symbol α q)) := by ring
    _ ≤ freq p * (((4^m - 1) * freq p * hsWeight m q) * (d * freq p ^ (α - 2))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hgap hd hs (mul_nonneg (mul_nonneg h4 hx.le) (weight_nonneg m q))) hx.le
    _ = _ := by rw [← hpow]; ring

theorem high_block {α : ℝ} (hu : α ≤ 2) (m : ℕ) {p q r : Mode} (h : p + q + r = 0)
    (hpq : freq p ≤ freq q)
    (hd : |drift α q p| ≤ (2 - α) * freq p ^ α) :
    |wedge p q * ((hsWeight m q - hsWeight m p) * (symbol α r - symbol α q))| ≤
      (2 - α) * freq p ^ α * hsWeight m q := by
  have hr : symbol α r = symbol α (q + p) := by
    rw [eq_neg_of_add_eq_zero_right h, add_comm p q]
    simp only [symbol, neg_eq_zero, Prod.fst_neg, Prod.snd_neg, Int.cast_neg, neg_sq]
  have hh : wedge p q * ((hsWeight m q - hsWeight m p) * (symbol α r - symbol α q)) =
      drift α q p * (hsWeight m q - hsWeight m p) := by
    rw [hr, drift, wedge_swap q p]
    ring
  have hw := sub_nonneg.mpr (weight_le m hpq)
  rw [hh, abs_mul, abs_of_nonneg hw]
  exact mul_le_mul hd (sub_le_self _ (weight_nonneg m p)) hw
    (mul_nonneg (sub_nonneg.mpr hu) (Real.rpow_nonneg (freq_nonneg p) _))

theorem bound {α d : ℝ} (hu : α ≤ 2) (m : ℕ) {p q r : Mode} (hp : p ≠ 0)
    (h : p + q + r = 0) (hpq : freq p ≤ freq q) (hqr : freq q ≤ freq r)
    (hlo : symbol α p - symbol α q ≤ d * freq p ^ (α - 2))
    (hhi : |drift α q p| ≤ (2 - α) * freq p ^ α) :
    |cycle α m p q r| ≤ ((4^m - 1) * d + (2 - α)) * freq p ^ α * hsWeight m q := by
  rw [cycle, mul_add]
  exact (abs_add_le _ _).trans ((add_le_add (low_block hu m hp h hpq hqr hlo)
    (high_block hu m h hpq hhi)).trans_eq (by ring))

end Triad

/-- Tame ordered coefficient. The constant is independent of the exponent
all the way to 2. Zero modes are handled before any negative power is used. -/
theorem cycle_bound_sorted {α : ℝ} (hα : 1 < α) (hu : α ≤ 2) (m : ℕ)
    {p q r : Mode} (h : p + q + r = 0) (hpq : freq p ≤ freq q) (hqr : freq q ≤ freq r) :
    |cycle α m p q r| ≤ 4^m * freq p ^ α * hsWeight m q := by
  by_cases hp : p = 0
  · rw [hp, cycle, wedge_zero_left, zero_mul, abs_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (freq_nonneg _) _))
      (Triad.weight_nonneg m q)
  have hd : symbol α p - symbol α q ≤ 1 * freq p ^ (α - 2) := by
    rw [one_mul, ← symbol_eq_freq _ hp]
    apply sub_le_self
    unfold symbol
    split <;> positivity
  refine (Triad.bound hu m hp h hpq hqr hd (abs_drift_le hα hu q p)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (freq_nonneg _) _))
    (Triad.weight_nonneg m q)

/-- Endpoint form of the same bound. It vanishes at α = 2 and measures
how the cancellation deteriorates at widely separated frequencies. -/
theorem cycle_bound_sorted_log {α : ℝ} (hα : 1 < α) (hu : α ≤ 2) (m : ℕ)
    {p q r : Mode} (hp : p ≠ 0) (h : p + q + r = 0)
    (hpq : freq p ≤ freq q) (hqr : freq q ≤ freq r) :
    |cycle α m p q r| ≤ (2 - α) * (1 + (4^m - 1) * Real.log (freq q / freq p)) *
      freq p ^ α * hsWeight m q := by
  have hq : q ≠ 0 := by
    intro hq
    have hy := (freq_pos hp).trans_le hpq
    rw [hq, freq_zero] at hy
    exact (lt_irrefl _) hy
  have hd : symbol α p - symbol α q ≤
      (2 - α) * Real.log (freq q / freq p) * freq p ^ (α - 2) := by
    rw [symbol_eq_freq _ hp, symbol_eq_freq _ hq]
    exact Triad.rpow_gap_log (freq_pos hp) hpq
  exact (Triad.bound hu m hp h hpq hqr hd (abs_drift_le hα hu q p)).trans_eq (by ring)

namespace Triad

/-- If p is a lowest frequency, the other weights may be shared evenly. -/
theorem least_first {α : ℝ} (hα : 1 < α) (hu : α ≤ 2) (m : ℕ)
    {p q r : Mode} (h : p + q + r = 0) (hpq : freq p ≤ freq q) (hpr : freq p ≤ freq r) :
    |cycle α m p q r| ≤
      4^m * (freq p ^ α * Real.sqrt (hsWeight m q) * Real.sqrt (hsWeight m r)) := by
  have aux (q r : Mode) (he : p + q + r = 0) (h₁ : freq p ≤ freq q) (h₂ : freq q ≤ freq r) :
      |cycle α m p q r| ≤
        4^m * (freq p ^ α * Real.sqrt (hsWeight m q) * Real.sqrt (hsWeight m r)) := by
    have hb : hsWeight m q ≤ Real.sqrt (hsWeight m q) * Real.sqrt (hsWeight m r) := by
      calc
        _ = Real.sqrt (hsWeight m q) * Real.sqrt (hsWeight m q) :=
          (Real.mul_self_sqrt (weight_nonneg _ _)).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (weight_le _ h₂))
          (Real.sqrt_nonneg _)
    exact (cycle_bound_sorted hα hu m he h₁ h₂).trans
      ((mul_le_mul_of_nonneg_left hb (mul_nonneg (by positivity)
        (Real.rpow_nonneg (freq_nonneg p) α))).trans_eq (by ring))
  rcases le_total (freq q) (freq r) with hqr | hrq
  · exact aux q r h hpq hqr
  · have he : q + p + r = 0 := by rwa [add_comm q p]
    have he' : p + r + q = 0 := by rwa [add_right_comm]
    rw [cycle_swap, cycle_rot α m he]
    exact (aux r q he' hpr hrq).trans_eq (by ring)

end Triad

/-- Symmetric coefficient bound without a choice of ordering. -/
theorem cycle_bound {α : ℝ} (hα : 1 < α) (hu : α ≤ 2) (m : ℕ)
    {p q r : Mode} (h : p + q + r = 0) :
    |cycle α m p q r| ≤ 4^m *
      (freq p ^ α * Real.sqrt (hsWeight m q) * Real.sqrt (hsWeight m r) +
       freq q ^ α * Real.sqrt (hsWeight m r) * Real.sqrt (hsWeight m p) +
       freq r ^ α * Real.sqrt (hsWeight m p) * Real.sqrt (hsWeight m q)) := by
  have h' : q + r + p = 0 := by rwa [add_comm _ p, ← add_assoc]
  have h'' : r + p + q = 0 := by rwa [add_assoc, add_comm r]
  have hnonneg (a b c : Mode) :
      0 ≤ freq a ^ α * Real.sqrt (hsWeight m b) * Real.sqrt (hsWeight m c) :=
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
  · exact (Triad.least_first hα hu m h hpq hpr).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hq, hr]) hh)
  · rw [Triad.cycle_rot α m h]
    exact (Triad.least_first hα hu m h' hqr hqp).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hp, hr]) hh)
  · rw [Triad.cycle_rot α m h, Triad.cycle_rot α m h']
    exact (Triad.least_first hα hu m h'' hrp hrq).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hp, hq]) hh)

namespace Triad

private theorem young_slot (α : ℝ) (m : ℕ) (a : Mode → ℂ) (p q r : Mode) :
    (freq p ^ α * Real.sqrt (hsWeight m q) * Real.sqrt (hsWeight m r)) *
      (‖a p‖ * ‖a q‖ * ‖a r‖) ≤
        freq p ^ α * ‖a p‖ * (hsWeight m q * ‖a q‖^2 + hsWeight m r * ‖a r‖^2) / 2 := by
  have hy := sq_nonneg (Real.sqrt (hsWeight m q) * ‖a q‖ - Real.sqrt (hsWeight m r) * ‖a r‖)
  rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt (weight_nonneg _ _),
    Real.sq_sqrt (weight_nonneg _ _)] at hy
  linarith only [mul_nonneg (mul_nonneg (Real.rpow_nonneg (freq_nonneg p) α)
    (norm_nonneg (a p))) hy]

end Triad

/-- The three low-high pairs have separated nonnegative majorants suitable
for summing on the entire resonance plane, including Galerkin cutoffs. -/
theorem cycle_bound_product {α : ℝ} (hα : 1 < α) (hu : α ≤ 2) (m : ℕ) (a : Mode → ℂ)
    {p q r : Mode} (h : p + q + r = 0) :
    |cycle α m p q r| * ‖a p‖ * ‖a q‖ * ‖a r‖ ≤ (4^m / 2) *
      (freq p ^ α * ‖a p‖ * (hsWeight m q * ‖a q‖^2 + hsWeight m r * ‖a r‖^2) +
       freq q ^ α * ‖a q‖ * (hsWeight m r * ‖a r‖^2 + hsWeight m p * ‖a p‖^2) +
       freq r ^ α * ‖a r‖ * (hsWeight m p * ‖a p‖^2 + hsWeight m q * ‖a q‖^2)) := by
  have h₀ := mul_le_mul_of_nonneg_right (cycle_bound hα hu m h)
    (show 0 ≤ ‖a p‖ * ‖a q‖ * ‖a r‖ by positivity)
  have h₁ := add_le_add (add_le_add (Triad.young_slot α m a p q r)
    (Triad.young_slot α m a q r p)) (Triad.young_slot α m a r p q)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (4 : ℝ)^m by positivity)
  linarith only [h₀, h₂]

end GsqgSingular
