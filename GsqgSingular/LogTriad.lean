module

public import GsqgSingular.TriadBound

@[expose] public section

/-!
# Endpoint estimate for a varying Sobolev exponent

The derivative of the weight with respect to the order absorbs the logarithmic
loss in the low symbol difference. The exponential factor in the definition
of the weight includes the contribution at frequency zero.
-/
noncomputable section
namespace GsqgSingular.LogTriad

def factor (k : Mode) : ℝ := 1 + Real.log (1 + freq k ^ 2)
def wt (s : ℝ) (k : Mode) : ℝ := Real.exp (s * factor k)
def dw (s : ℝ) (k : Mode) : ℝ := factor k * wt s k

def cyc (α s : ℝ) (p q r : Mode) : ℝ :=
  wedge p q * ((wt s r - wt s q) * (symbol α p - symbol α q) +
    (wt s q - wt s p) * (symbol α r - symbol α q))

theorem one_le_factor (k : Mode) : 1 ≤ factor k :=
  le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _)))

theorem factor_pos (k : Mode) : 0 < factor k := zero_lt_one.trans_le (one_le_factor k)

theorem wt_pos (s : ℝ) (k : Mode) : 0 < wt s k := Real.exp_pos _

theorem dw_pos (s : ℝ) (k : Mode) : 0 < dw s k := mul_pos (factor_pos k) (wt_pos s k)

theorem wt_le_dw (s : ℝ) (k : Mode) : wt s k ≤ dw s k :=
  le_mul_of_one_le_left (wt_pos s k).le (one_le_factor k)

theorem factor_le {p q : Mode} (h : freq p ≤ freq q) : factor p ≤ factor q :=
  add_le_add_right (Real.log_le_log (by positivity)
    (add_le_add_right (pow_le_pow_left₀ (freq_nonneg _) h 2) _)) _

theorem wt_le {s : ℝ} (hs : 0 ≤ s) {p q : Mode} (h : freq p ≤ freq q) :
    wt s p ≤ wt s q :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (factor_le h) hs)

theorem dw_le {s : ℝ} (hs : 0 ≤ s) {p q : Mode} (h : freq p ≤ freq q) :
    dw s p ≤ dw s q := mul_le_mul (factor_le h) (wt_le hs h) (wt_pos _ _).le (factor_pos _).le

/-- Bound the quotient of neighbouring weights by its value at order five.
The constants do not depend on the order in the variable-order energy. -/
theorem quotient_le {s : ℝ} (hs : s ≤ 5) {q r : Mode} (h : freq q ≤ freq r) :
    wt s r / wt s q ≤ (1 + freq r ^ 2) ^ 5 / (1 + freq q ^ 2) ^ 5 := by
  have hb : 0 < 1 + freq q ^ 2 := by positivity
  have ha : 0 < 1 + freq r ^ 2 := by positivity
  rw [wt, wt, ← Real.exp_sub, ← div_pow, ← Real.rpow_natCast,
    Real.rpow_def_of_pos (div_pos ha hb), Real.log_div ha.ne' hb.ne']
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr (factor_le h))
  unfold factor at hh ⊢
  norm_num
  linarith only [hh]

theorem weight_gap {s : ℝ} (hs : s ≤ 5) {p q r : Mode} (h : p + q + r = 0)
    (hpq : freq p ≤ freq q) (hqr : freq q ≤ freq r) :
    freq q * (wt s r - wt s q) ≤ 1023 * freq p * wt s q := by
  let A := (1 + freq r ^ 2)^5
  let B := (1 + freq q ^ 2)^5
  have hb : 0 < B := by unfold B; positivity
  have hdiv : wt s r * B ≤ A * wt s q :=
    (div_le_div_iff₀ (wt_pos s q) hb).mp (quotient_le hs hqr)
  have hgap : freq q * (A - B) ≤ 1023 * freq p * B := by
    have hsum : freq r ≤ freq p + freq q := by
      rw [eq_neg_of_add_eq_zero_right h, freq_neg]
      exact freq_add_le _ _
    simpa only [show (4:ℝ)^5 - 1 = 1023 by norm_num] using
      Triad.weight_gap 5 (freq_nonneg p) hpq hqr hsum
  apply le_of_mul_le_mul_right _ hb
  calc
    _ = freq q * (wt s r * B - B * wt s q) := by ring
    _ ≤ freq q * (A * wt s q - B * wt s q) :=
      mul_le_mul_of_nonneg_left (sub_le_sub hdiv le_rfl) (freq_nonneg q)
    _ = freq q * (A - B) * wt s q := by ring
    _ ≤ (1023 * freq p * B) * wt s q :=
      mul_le_mul_of_nonneg_right hgap (wt_pos _ _).le
    _ = _ := by ring

/-- The exponential gap in the negative power is controlled by the
factor attached to the high Sobolev slot. The low input must be nonzero. -/
theorem symbol_gap {α : ℝ} (hu : α ≤ 2) {p q : Mode} (hp : p ≠ 0)
    (hpq : freq p ≤ freq q) :
    0 ≤ symbol α p - symbol α q ∧
    symbol α p - symbol α q ≤ (2 - α) * factor q * freq p ^ (α - 2) := by
  have hx := freq_pos hp
  have hy := hx.trans_le hpq
  have hq : q ≠ 0 := by
    intro hq
    rw [hq, freq_zero] at hy
    exact (lt_irrefl _) hy
  rw [symbol_eq_freq _ hp, symbol_eq_freq _ hq]
  refine ⟨sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hx hpq (sub_nonpos.mpr hu)),
    (Triad.rpow_gap_log hx hpq).trans ?_⟩
  have hlog : Real.log (freq q / freq p) ≤ factor q := by
    have hrat : freq q / freq p ≤ 1 + freq q^2 := by
      refine (div_le_self hy.le (one_le_freq hp)).trans ?_
      nlinarith only [sq_nonneg (freq q - 1/2)]
    exact (Real.log_le_log (div_pos hy hx) hrat).trans (le_add_of_nonneg_left zero_le_one)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hu)) (Real.rpow_nonneg hx.le _)

theorem cycle_rot (α s : ℝ) {p q r : Mode} (h : p + q + r = 0) :
    cyc α s p q r = cyc α s q r p := by
  unfold cyc
  rw [Triad.wedge_rot h]
  ring

theorem cycle_swap (α s : ℝ) (p q r : Mode) :
    cyc α s p q r = cyc α s q p r := by
  unfold cyc
  rw [wedge_swap p q]
  ring

theorem low_block {α s : ℝ} (hu : α ≤ 2) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 5)
    {p q r : Mode} (hp : p ≠ 0)
    (h : p + q + r = 0) (hpq : freq p ≤ freq q) (hqr : freq q ≤ freq r) :
    |wedge p q * ((wt s r - wt s q) * (symbol α p - symbol α q))| ≤
      (2 - α) * 1023 * freq p ^ α * dw s q := by
  have hx := freq_pos hp
  obtain ⟨hs,hd⟩ := symbol_gap hu hp hpq
  have hw := sub_nonneg.mpr (wt_le hs₀ hqr)
  have hgap := weight_gap hs₁ h hpq hqr
  have hpow : freq p ^ 2 * freq p ^ (α - 2) = freq p ^ α := by
    rw [← Real.rpow_two, ← Real.rpow_add hx, add_sub_cancel]
  rw [abs_mul, abs_mul, abs_of_nonneg hw, abs_of_nonneg hs]
  calc
    _ ≤ (freq p * freq q) * ((wt s r - wt s q) * (symbol α p - symbol α q)) :=
      mul_le_mul_of_nonneg_right (abs_wedge_le p q) (mul_nonneg hw hs)
    _ = freq p * ((freq q * (wt s r - wt s q)) * (symbol α p - symbol α q)) := by ring
    _ ≤ freq p * ((1023 * freq p * wt s q) *
        ((2 - α) * factor q * freq p ^ (α - 2))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hgap hd hs (mul_nonneg (by positivity) (wt_pos s q).le)) hx.le
    _ = _ := by rw [← hpow, dw]; ring

theorem high_block {α s : ℝ} (hα : 1 < α) (hu : α ≤ 2) (hs : 0 ≤ s)
    {p q r : Mode} (h : p + q + r = 0) (hpq : freq p ≤ freq q) :
    |wedge p q * ((wt s q - wt s p) * (symbol α r - symbol α q))| ≤
      (2 - α) * freq p ^ α * dw s q := by
  have hr : symbol α r = symbol α (q + p) := by
    rw [eq_neg_of_add_eq_zero_right h, add_comm p q]
    simp only [symbol, neg_eq_zero, Prod.fst_neg, Prod.snd_neg, Int.cast_neg, neg_sq]
  have hh : wedge p q * ((wt s q - wt s p) * (symbol α r - symbol α q)) =
      drift α q p * (wt s q - wt s p) := by
    rw [hr, drift, wedge_swap q p]
    ring
  have hw := sub_nonneg.mpr (wt_le hs hpq)
  rw [hh, abs_mul, abs_of_nonneg hw]
  exact mul_le_mul (abs_drift_le hα hu q p)
    ((sub_le_self _ (wt_pos s p).le).trans (wt_le_dw s q)) hw
    (mul_nonneg (sub_nonneg.mpr hu) (Real.rpow_nonneg (freq_nonneg p) _))

/-- The logarithmic factor is included in the variable-order derivative. -/
theorem cycle_bound_sorted_nonneg {α s : ℝ} (hα : 1 < α) (hu : α ≤ 2) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 5)
    {p q r : Mode} (h : p + q + r = 0) (hpq : freq p ≤ freq q) (hqr : freq q ≤ freq r) :
    |cyc α s p q r| ≤ (2 - α) * 1024 * freq p ^ α * dw s q := by
  by_cases hp : p = 0
  · rw [hp, cyc, wedge_zero_left, zero_mul, abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (by norm_num))
      (Real.rpow_nonneg (freq_nonneg _) _)) (dw_pos s q).le
  rw [cyc, mul_add]
  exact (abs_add_le _ _).trans ((add_le_add (low_block hu hs₀ hs₁ hp h hpq hqr)
    (high_block hα hu hs₀ h hpq)).trans_eq (by ring))

/-- If p is a lowest frequency, the other weights may be shared evenly. -/
theorem least_first_nonneg {α s : ℝ} (hα : 1 < α) (hu : α ≤ 2) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 5)
    {p q r : Mode} (h : p + q + r = 0) (hpq : freq p ≤ freq q) (hpr : freq p ≤ freq r) :
    |cyc α s p q r| ≤
      (2 - α) * 1024 * (freq p ^ α * Real.sqrt (dw s q) * Real.sqrt (dw s r)) := by
  have aux (q r : Mode) (he : p + q + r = 0) (h₁ : freq p ≤ freq q) (h₂ : freq q ≤ freq r) :
      |cyc α s p q r| ≤
        (2 - α) * 1024 * (freq p ^ α * Real.sqrt (dw s q) * Real.sqrt (dw s r)) := by
    have hb : dw s q ≤ Real.sqrt (dw s q) * Real.sqrt (dw s r) := by
      calc
        _ = Real.sqrt (dw s q) * Real.sqrt (dw s q) :=
          (Real.mul_self_sqrt (dw_pos _ _).le).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (dw_le hs₀ h₂))
          (Real.sqrt_nonneg _)
    have hc : 0 ≤ (2 - α) * 1024 := mul_nonneg (sub_nonneg.mpr hu) (by norm_num)
    exact (cycle_bound_sorted_nonneg hα hu hs₀ hs₁ he h₁ h₂).trans
      ((mul_le_mul_of_nonneg_left hb
        (mul_nonneg hc (Real.rpow_nonneg (freq_nonneg p) α))).trans_eq (by ring))
  rcases le_total (freq q) (freq r) with hqr | hrq
  · exact aux q r h hpq hqr
  · have he : q + p + r = 0 := by rwa [add_comm q p]
    have he' : p + r + q = 0 := by rwa [add_right_comm]
    rw [cycle_swap, cycle_rot α s he]
    exact (aux r q he' hpr hrq).trans_eq (by ring)

/-- Symmetric coefficient bound without a choice of ordering. -/
theorem cycle_bound_nonneg {α s : ℝ} (hα : 1 < α) (hu : α ≤ 2) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 5)
    {p q r : Mode} (h : p + q + r = 0) :
    |cyc α s p q r| ≤ (2 - α) * 1024 *
      (freq p ^ α * Real.sqrt (dw s q) * Real.sqrt (dw s r) +
       freq q ^ α * Real.sqrt (dw s r) * Real.sqrt (dw s p) +
       freq r ^ α * Real.sqrt (dw s p) * Real.sqrt (dw s q)) := by
  have h' : q + r + p = 0 := by rwa [add_comm _ p, ← add_assoc]
  have h'' : r + p + q = 0 := by rwa [add_assoc, add_comm r]
  have hnonneg (a b c : Mode) :
      0 ≤ freq a ^ α * Real.sqrt (dw s b) * Real.sqrt (dw s c) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (freq_nonneg a) α)
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hp := hnonneg p q r
  have hq := hnonneg q r p
  have hr := hnonneg r p q
  have hh : 0 ≤ (2 - α) * 1024 := mul_nonneg (sub_nonneg.mpr hu) (by norm_num)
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
  · exact (least_first_nonneg hα hu hs₀ hs₁ h hpq hpr).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hq, hr]) hh)
  · rw [cycle_rot α s h]
    exact (least_first_nonneg hα hu hs₀ hs₁ h' hqr hqp).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hp, hr]) hh)
  · rw [cycle_rot α s h, cycle_rot α s h']
    exact (least_first_nonneg hα hu hs₀ hs₁ h'' hrp hrq).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hp, hq]) hh)

private theorem young_slot (α s : ℝ) (a : Mode → ℂ) (p q r : Mode) :
    (freq p ^ α * Real.sqrt (dw s q) * Real.sqrt (dw s r)) *
      (‖a p‖ * ‖a q‖ * ‖a r‖) ≤
        freq p ^ α * ‖a p‖ * (dw s q * ‖a q‖^2 + dw s r * ‖a r‖^2) / 2 := by
  have hy := sq_nonneg (Real.sqrt (dw s q) * ‖a q‖ - Real.sqrt (dw s r) * ‖a r‖)
  rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt (dw_pos _ _).le,
    Real.sq_sqrt (dw_pos _ _).le] at hy
  linarith only [mul_nonneg (mul_nonneg (Real.rpow_nonneg (freq_nonneg p) α)
    (norm_nonneg (a p))) hy]

/-- The three low-high pairs have separated nonnegative majorants suitable
for summing on the entire resonance plane, including Galerkin cutoffs. -/
theorem cycle_bound_product_nonneg {α s : ℝ} (hα : 1 < α) (hu : α ≤ 2)
    (hs₀ : 0 ≤ s) (hs₁ : s ≤ 5) (a : Mode → ℂ)
    {p q r : Mode} (h : p + q + r = 0) :
    |cyc α s p q r| * ‖a p‖ * ‖a q‖ * ‖a r‖ ≤ ((2 - α) * 1024 / 2) *
      (freq p ^ α * ‖a p‖ * (dw s q * ‖a q‖^2 + dw s r * ‖a r‖^2) +
       freq q ^ α * ‖a q‖ * (dw s r * ‖a r‖^2 + dw s p * ‖a p‖^2) +
       freq r ^ α * ‖a r‖ * (dw s p * ‖a p‖^2 + dw s q * ‖a q‖^2)) := by
  have h₀ := mul_le_mul_of_nonneg_right (cycle_bound_nonneg hα hu hs₀ hs₁ h)
    (show 0 ≤ ‖a p‖ * ‖a q‖ * ‖a r‖ by positivity)
  have h₁ := add_le_add (add_le_add (young_slot α s a p q r)
    (young_slot α s a q r p)) (young_slot α s a r p q)
  have hc : 0 ≤ (2 - α) * 1024 := mul_nonneg (sub_nonneg.mpr hu) (by norm_num)
  have h₂ := mul_le_mul_of_nonneg_left h₁ hc
  linarith only [h₀, h₂]

theorem cycle_bound_sorted {α s : ℝ} (hα : 1 < α) (hu : α ≤ 2) (hs₀ : 4 ≤ s) (hs₁ : s ≤ 5)
    {p q r : Mode} (h : p + q + r = 0) (hpq : freq p ≤ freq q) (hqr : freq q ≤ freq r) :
    |cyc α s p q r| ≤ (2 - α) * 1024 * freq p ^ α * dw s q :=
  cycle_bound_sorted_nonneg hα hu (by linarith only [hs₀]) hs₁ h hpq hqr

theorem least_first {α s : ℝ} (hα : 1 < α) (hu : α ≤ 2) (hs₀ : 4 ≤ s) (hs₁ : s ≤ 5)
    {p q r : Mode} (h : p + q + r = 0) (hpq : freq p ≤ freq q) (hpr : freq p ≤ freq r) :
    |cyc α s p q r| ≤
      (2 - α) * 1024 * (freq p ^ α * Real.sqrt (dw s q) * Real.sqrt (dw s r)) :=
  least_first_nonneg hα hu (by linarith only [hs₀]) hs₁ h hpq hpr

theorem cycle_bound {α s : ℝ} (hα : 1 < α) (hu : α ≤ 2) (hs₀ : 4 ≤ s) (hs₁ : s ≤ 5)
    {p q r : Mode} (h : p + q + r = 0) :
    |cyc α s p q r| ≤ (2 - α) * 1024 *
      (freq p ^ α * Real.sqrt (dw s q) * Real.sqrt (dw s r) +
       freq q ^ α * Real.sqrt (dw s r) * Real.sqrt (dw s p) +
       freq r ^ α * Real.sqrt (dw s p) * Real.sqrt (dw s q)) :=
  cycle_bound_nonneg hα hu (by linarith only [hs₀]) hs₁ h

theorem cycle_bound_product {α s : ℝ} (hα : 1 < α) (hu : α ≤ 2)
    (hs₀ : 4 ≤ s) (hs₁ : s ≤ 5) (a : Mode → ℂ)
    {p q r : Mode} (h : p + q + r = 0) :
    |cyc α s p q r| * ‖a p‖ * ‖a q‖ * ‖a r‖ ≤ ((2 - α) * 1024 / 2) *
      (freq p ^ α * ‖a p‖ * (dw s q * ‖a q‖^2 + dw s r * ‖a r‖^2) +
       freq q ^ α * ‖a q‖ * (dw s r * ‖a r‖^2 + dw s p * ‖a p‖^2) +
       freq r ^ α * ‖a r‖ * (dw s p * ‖a p‖^2 + dw s q * ‖a q‖^2)) :=
  cycle_bound_product_nonneg hα hu (by linarith only [hs₀]) hs₁ a h

end GsqgSingular.LogTriad
