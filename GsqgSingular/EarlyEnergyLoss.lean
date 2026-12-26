/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyDynamics
public import GsqgSingular.EarlyEnergyGain
public import GsqgSingular.PacketBudgetGeometry

@[expose] public section

/-!
# A common upper bound for the slice costs

Separate the long-time linear loss from terms charged to the small
energy. Both bounds are uniform on the initial interval.
-/

noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace GsqgSingular.EarlyEnergy
open StripTimes PacketBudget

def linearFactor (m : ℕ) (C L D : ℝ) :=
  (m:ℝ) + 2*(2^m + 2^m*(2^m*(12*C*(L*D)))) + 2

def quadraticFactor (m : ℕ) (C L : ℝ) :=
  2*(2^m*(2^m*(24*C*L))) + 8*C*L

variable {m : ℕ} {Q P d A ν Y : ℝ} {c : Costs}

theorem linearFactor_nonneg {C L D : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) (hD : 0 ≤ D) (m : ℕ) :
    0 ≤ linearFactor m C L D := by unfold linearFactor; positivity

theorem quadraticFactor_nonneg {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) (m : ℕ) :
    0 ≤ quadraticFactor m C L := by unfold quadraticFactor; positivity

theorem low_cost (hQ : 1 ≤ Q) (hP : 0 ≤ P) (h₁ : P^m ≤ Q)
    (hC : 0 ≤ c.C) (hL : 0 ≤ c.L) (hD : 0 ≤ c.D)
    (hB : c.B ≤ Q^(-990:ℝ)) (hg : ν * (c.C+c.J) ≤ 2*c.C*Q^(-990:ℝ)) :
    c.low m P (Q^5*Q^4) ν ≤
      (2^m + 2^m*(2^m*(12*c.C*(c.L*c.D)))) * Q^(-2:ℝ) := by
  have hq := zero_lt_one.trans_le hQ
  have hK : Q^5*Q^4 = Q^(9:ℝ) := by rw [← pow_add, ← Real.rpow_natCast]; norm_num
  have h₀ : Q^(-990:ℝ)*(Q^(9:ℝ)*Q) ≤ Q^(-2:ℝ) := by
    rw [← Real.rpow_add_one hq.ne', ← Real.rpow_add hq]
    exact Real.rpow_le_rpow_of_exponent_le hQ (by norm_num)
  have h₂ : c.B * (Q^5*Q^4 * P^m) ≤ Q^(-2:ℝ) := by
    rw [hK]
    exact (mul_le_mul hB (mul_le_mul_of_nonneg_left h₁ (by positivity))
      (by positivity) (by positivity)).trans h₀
  have h₃ : Q^(-990:ℝ)*Q ≤ Q^(-2:ℝ) := by
    rw [← Real.rpow_add_one hq.ne']
    exact Real.rpow_le_rpow_of_exponent_le hQ (by norm_num)
  have hh : ν*(c.C+c.J)*P^m ≤ 2*c.C*Q^(-2:ℝ) := by
    refine (mul_le_mul hg h₁ (by positivity) (by positivity)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h₃ (by positivity)
  rw [Costs.low, add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left h₂ (by positivity)) ?_
  have he := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (2:ℝ)^m * 2^m * 6 * (c.L*c.D))
  linarith only [he]

theorem linear_cost (hQ : 1 ≤ Q) (hP : 0 ≤ P) (h₁ : P^m ≤ Q)
    (hC : 0 ≤ c.C) (hL : 0 ≤ c.L) (hD : 0 ≤ c.D)
    (hB : c.B ≤ Q^(-990:ℝ)) (hg : ν * (c.C+c.J) ≤ 2*c.C*Q^(-990:ℝ))
    (hY : |Y| ≤ Q^3) (hZ : c.Z ≤ Q^4) (hd : Q^6 ≤ d) :
    c.linear m P (Q^5) (Q^5*Q^4) d Y ν ≤ linearFactor m c.C c.L c.D * Q^(-2:ℝ) := by
  have hq := zero_lt_one.trans_le hQ
  have hs : |Y|/Q^5 ≤ Q^(-2:ℝ) := by
    refine (div_le_div_of_nonneg_right hY (by positivity : 0 ≤ Q^5)).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_sub hq]
    norm_num
  have he : c.Z/d ≤ Q^(-2:ℝ) := by
    refine (div_le_div₀ (by positivity) hZ (by positivity) hd).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_sub hq]
    norm_num
  have hb := hB.trans (Real.rpow_le_rpow_of_exponent_le hQ (show (-990:ℝ) ≤ -2 by norm_num))
  have hu := low_cost hQ hP h₁ hC hL hD hB hg
  unfold Costs.linear linearFactor
  linarith only [he,hb,hu,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) m)]

theorem quadratic_cost (hQ : 1 ≤ Q) (hC : 0 ≤ c.C) (hL : 0 ≤ c.L)
    (hA : 1 ≤ A) (hν : ν ≤ 1) (hg : ν * (c.C+c.J) ≤ 2*c.C*Q^(-990:ℝ)) (m : ℕ) :
    c.quadratic m ν A ≤ quadraticFactor m c.C c.L * A^3 := by
  have hq := zero_lt_one.trans_le hQ
  have ha := zero_lt_one.trans_le hA
  have hs := hg.trans (mul_le_of_le_one_right (mul_nonneg zero_le_two hC)
    (Real.rpow_le_one_of_one_le_of_nonpos hQ (by norm_num)))
  have h₁ := mul_le_mul_of_nonneg_left hs
    (by positivity : 0 ≤ 2*((2:ℝ)^m * 2^m * 12*c.L*A^3))
  have h₂ : ν*A ≤ A^3 :=
    (mul_le_of_le_one_left ha.le hν).trans (le_self_pow₀ hA (by decide))
  have h₃ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 8*c.C*c.L)
  unfold Costs.quadratic Costs.remainder Costs.high quadraticFactor
  linarith only [h₁,h₃]

theorem budget_width {α : ℝ} (ha : 1 < α) (hb : α < 2) (m : ℕ) :
    ∀ᶠ l : ℝ in atTop, (l^2)^m ≤ q l ∧ (q l)^6 ≤ radius α 20 l := by
  filter_upwards [power_absorbed 1 ((2*m:ℕ):ℝ) zero_lt_one,
    radius_large (zero_lt_one.trans ha) hb (by norm_num : (1:ℝ) ≤ 20)
      zero_lt_one ((6:ℕ):ℝ)] with l hl hd
  rw [one_mul, Real.rpow_natCast, Real.rpow_one, pow_mul] at hl
  rw [one_mul, Real.rpow_natCast] at hd
  exact ⟨hl,hd⟩

theorem time_majorant : ∀ᶠ l : ℝ in atTop, nextScale l ^ 40 ≤ q l := by
  filter_upwards [power_absorbed 1 (5/4*40) zero_lt_one,
    eventually_ge_atTop 0] with l h hl
  rw [one_mul, Real.rpow_mul hl, Real.rpow_one,
    show (40:ℝ) = ((40:ℕ):ℝ) by norm_num, Real.rpow_natCast] at h
  exact h

theorem linear_budget (G : ℝ) (hG : 0 ≤ G) :
    ∀ᶠ l : ℝ in atTop, ∀ T : ℝ, T ≤ nextScale l^40 →
      T * (G * q l ^ (-2:ℝ)) ≤ 1/8 := by
  filter_upwards [time_majorant, tendsto_q.eventually_ge_atTop (8*G)] with l ht hg
  intro T hT
  have hQ := q_pos l
  refine (mul_le_mul_of_nonneg_right (hT.trans ht) (by positivity : 0 ≤ G*q l^(-2:ℝ))).trans ?_
  rw [mul_left_comm, mul_comm (q l), ← Real.rpow_add_one hQ.ne']
  rw [show (-2:ℝ)+1 = -1 by norm_num, Real.rpow_neg_one, ← div_eq_mul_inv,
    div_le_iff₀ hQ]
  linarith only [hg]

end GsqgSingular.EarlyEnergy
