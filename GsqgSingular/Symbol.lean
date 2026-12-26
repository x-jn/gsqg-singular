module

public import GsqgSingular.TriadDefs
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A contracted multiplier estimate with its endpoint factor

Pair the two equal scalar-error slots at frequencies p and −p−q. The
difference of the two singular velocity multipliers contracted against q
is bounded by (2−α)|q|^α, independently of p. The factor 2−α follows from
the concavity of the positive power t ↦ t^(2−α).
-/
noncomputable section
namespace GsqgSingular

theorem freq_nonneg (k : Mode) : 0 ≤ freq k := Real.sqrt_nonneg _

@[simp] theorem freq_zero : freq 0 = 0 := by simp [freq]

theorem freq_sq (k : Mode) : freq k ^ 2 = (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem freq_pos {k : Mode} (hk : k ≠ 0) : 0 < freq k := by
  apply Real.sqrt_pos_of_pos
  by_contra! h
  have hx : (k.1 : ℝ) = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (k.2 : ℝ)])
  have hy : (k.2 : ℝ) = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (k.1 : ℝ)])
  exact hk (Prod.ext (Int.cast_eq_zero.mp hx) (Int.cast_eq_zero.mp hy))

theorem one_le_freq {k : Mode} (hk : k ≠ 0) : 1 ≤ freq k := by
  refine (sq_le_sq₀ zero_le_one (freq_nonneg k)).mp ?_
  rw [freq_sq, one_pow]
  have h : (0 : ℝ) < (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by
    rw [← freq_sq]; exact sq_pos_of_pos (freq_pos hk)
  have h' : (0 : ℤ) < k.1 ^ 2 + k.2 ^ 2 := by exact_mod_cast h
  have h'' : (1 : ℤ) ≤ k.1 ^ 2 + k.2 ^ 2 := h'
  exact_mod_cast h''

@[simp] theorem freq_neg (k : Mode) : freq (-k) = freq k := by
  simp [freq]

theorem abs_fst_le_freq (k : Mode) : |(k.1 : ℝ)| ≤ freq k := by
  apply abs_le_of_sq_le_sq _ (freq_nonneg k)
  rw [freq_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem abs_snd_le_freq (k : Mode) : |(k.2 : ℝ)| ≤ freq k := by
  apply abs_le_of_sq_le_sq _ (freq_nonneg k)
  rw [freq_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem abs_wedge_le (p q : Mode) : |wedge p q| ≤ freq p * freq q := by
  apply abs_le_of_sq_le_sq _ (mul_nonneg (freq_nonneg p) (freq_nonneg q))
  rw [mul_pow, freq_sq, freq_sq]
  unfold wedge
  nlinarith only [sq_nonneg ((p.1 : ℝ) * q.1 + (p.2 : ℝ) * q.2)]

theorem wedge_swap (p q : Mode) : wedge p q = -wedge q p := by
  unfold wedge
  ring

@[simp] theorem wedge_zero_left (k : Mode) : wedge 0 k = 0 := by simp [wedge]
@[simp] theorem wedge_zero_right (k : Mode) : wedge k 0 = 0 := by simp [wedge]
@[simp] theorem wedge_self (k : Mode) : wedge k k = 0 := by unfold wedge; ring

theorem wedge_add_left (p q r : Mode) : wedge (p + q) r = wedge p r + wedge q r := by
  simp only [wedge, Prod.fst_add, Prod.snd_add, Int.cast_add]
  ring

theorem wedge_add_right (p q r : Mode) : wedge p (q + r) = wedge p q + wedge p r := by
  simp only [wedge, Prod.fst_add, Prod.snd_add, Int.cast_add]
  ring

theorem freq_add_le (p q : Mode) : freq (p + q) ≤ freq p + freq q := by
  have h : (p.1 : ℝ) * q.1 + (p.2 : ℝ) * q.2 ≤ freq p * freq q := by
    apply le_of_sq_le_sq _ (mul_nonneg (freq_nonneg p) (freq_nonneg q))
    rw [mul_pow, freq_sq, freq_sq]
    nlinarith only [sq_nonneg ((p.1 : ℝ) * q.2 - (p.2 : ℝ) * q.1)]
  apply le_of_sq_le_sq _ (add_nonneg (freq_nonneg p) (freq_nonneg q))
  rw [add_sq, freq_sq, freq_sq, freq_sq]
  simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]
  nlinarith only [h]

theorem symbol_eq_freq (α : ℝ) {k : Mode} (hk : k ≠ 0) :
    symbol α k = freq k ^ (α - 2) := by
  rw [symbol, ite_eq_right hk, ← freq_sq, ← Real.rpow_natCast_mul (freq_nonneg k)]
  congr 1
  ring

theorem freq_rpow (k : Mode) (α : ℝ) :
    freq k ^ α = ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ (α / 2) := by
  rw [← freq_sq, ← Real.rpow_natCast_mul (freq_nonneg k)]
  congr 1
  ring

/-- Tangent-line estimate for the positive power, retaining the upper
frequency in the denominator. The two radii need only be positive. -/
theorem radial_difference_le {δ r R : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hr : 0 < r) (hR : 0 < R) :
    r * (r ^ (-δ) - R ^ (-δ)) ≤ δ * (R - r) / R ^ δ := by
  have hb := rpow_one_add_le_one_add_mul_self (s := R / r - 1)
    (by linarith only [div_nonneg hR.le hr.le]) hδ hδ'
  rw [show 1 + (R / r - 1) = R / r by ring, Real.div_rpow hR.le hr.le] at hb
  have hrδ := Real.rpow_pos_of_pos hr δ
  have hRδ := Real.rpow_pos_of_pos hR δ
  rw [Real.rpow_neg hr.le, Real.rpow_neg hR.le]
  apply (le_div_iff₀ hRδ).mpr
  calc
    _ = r * (R ^ δ / r ^ δ - 1) := by field_simp
    _ ≤ r * (δ * (R / r - 1)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hb]) hr.le
    _ = δ * (R - r) := by field_simp

/-- If the gap is no larger than s, lose only s^(1−δ). -/
theorem radial_gap_le {δ r R s : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hr : 0 < r) (hrR : r ≤ R) (hgap : R - r ≤ s) :
    r * (r ^ (-δ) - R ^ (-δ)) ≤ δ * s ^ (1 - δ) := by
  refine (radial_difference_le hδ hδ' hr (hr.trans_le hrR)).trans ?_
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hδ
  rcases hrR.eq_or_lt with he | hlt
  · rw [he, sub_self, zero_div]
    exact Real.rpow_nonneg (by linarith) _
  have hu := sub_pos.mpr hlt
  calc
    _ ≤ (R - r) / (R - r) ^ δ :=
      div_le_div_of_nonneg_left hu.le (Real.rpow_pos_of_pos hu δ)
        (Real.rpow_le_rpow hu.le (sub_le_self _ hr.le) hδ)
    _ = (R - r) ^ (1 - δ) := by rw [Real.rpow_sub hu, Real.rpow_one]
    _ ≤ s ^ (1 - δ) := Real.rpow_le_rpow hu.le hgap (sub_nonneg.mpr hδ')

private theorem contracted_gap_le {δ r R s t : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hr : 0 < r) (hrR : r ≤ R) (hs : 0 < s) (hgap : R - r ≤ s) (ht : |t| ≤ r * s) :
    |t * (r ^ (-δ) - R ^ (-δ))| ≤ δ * s ^ (2 - δ) := by
  have hdiff := sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hr hrR (neg_nonpos.mpr hδ))
  rw [abs_mul, abs_of_nonneg hdiff]
  calc
    _ ≤ (r * s) * (r ^ (-δ) - R ^ (-δ)) := mul_le_mul_of_nonneg_right ht hdiff
    _ = r * (r ^ (-δ) - R ^ (-δ)) * s := mul_right_comm _ _ _
    _ ≤ δ * s ^ (1 - δ) * s :=
      mul_le_mul_of_nonneg_right (radial_gap_le hδ hδ' hr hrR hgap) hs.le
    _ = δ * s ^ (2 - δ) := by
      rw [show 2 - δ = 1 - δ + 1 by ring, Real.rpow_add hs, Real.rpow_one, mul_assoc]

/-- Contracting with the gradient frequency cancels the derivative loss
even when the velocity operator has positive order. The uniform factor
vanishes at the inactive endpoint. The zero modes are handled by the
determinant before any use of a negative power. -/
theorem abs_drift_le {α : ℝ} (hα : 1 < α) (h₂ : α ≤ 2) (p q : Mode) :
    |drift α p q| ≤ (2 - α) * freq q ^ α := by
  have hδ := sub_nonneg.mpr h₂
  have hδ' : 2 - α ≤ 1 := by linarith only [hα]
  have hb := mul_nonneg hδ (Real.rpow_nonneg (freq_nonneg q) α)
  by_cases hp : p = 0
  · simpa only [drift, hp, wedge_zero_left, zero_mul, abs_zero] using hb
  by_cases hq : q = 0
  · subst q
    simpa only [drift, wedge_zero_right, zero_mul, abs_zero] using hb
  have hw : wedge (p + q) q = wedge p q := by rw [wedge_add_left, wedge_self, add_zero]
  by_cases hpq : p + q = 0
  · rw [hpq, wedge_zero_left] at hw
    simpa only [drift, ← hw, zero_mul, abs_zero] using hb
  rw [drift, symbol_eq_freq α hp, symbol_eq_freq α hpq]
  have hneg : -(2 - α) = α - 2 := by ring
  rcases le_total (freq p) (freq (p + q)) with h | h
  · have hg : freq (p + q) - freq p ≤ freq q := by linarith only [freq_add_le p q]
    simpa only [hneg, sub_sub_cancel] using
      contracted_gap_le hδ hδ' (freq_pos hp) h (freq_pos hq) hg (abs_wedge_le p q)
  · have hg : freq p - freq (p + q) ≤ freq q := by
      have hx := freq_add_le (p + q) (-q)
      rw [add_neg_cancel_right, freq_neg] at hx
      linarith only [hx]
    have ht := abs_wedge_le (p + q) q
    rw [hw] at ht
    have H := contracted_gap_le hδ hδ' (freq_pos hpq) h (freq_pos hq) hg ht
    rw [hneg, sub_sub_cancel, abs_mul, abs_sub_comm] at H
    rwa [abs_mul]

end GsqgSingular
