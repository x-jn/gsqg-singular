module

public import GsqgSingular.TriadBound

@[expose] public section

/-!
# Nonuniform decay at the inactive endpoint

The estimate with a logarithmic separation factor cannot be replaced by one
with any vanishing prefactor multiplying just the original Sobolev weights.
This obstruction concerns the pointwise triad estimate only.
-/

noncomputable section
open Filter
open scoped Topology
namespace GsqgSingular

namespace Triad

private theorem large_radius {α : ℝ} (hu : α < 2) (N : ℝ) :
    ∃ n : ℕ, 1 ≤ (n : ℝ) ∧ N ≤ (n : ℝ) ∧
      ∀ k : Mode, (n : ℝ) ≤ freq k → symbol α k ≤ 1 / 4 := by
  have hδ := sub_pos.mpr hu
  obtain ⟨n,hn⟩ := exists_nat_gt (max (max 1 N) ((4 : ℝ) ^ (2 - α)⁻¹))
  have hN := (le_max_left _ _).trans hn.le
  have h1 := (le_max_left _ _).trans hN
  refine ⟨n, h1, (le_max_right _ _).trans hN, fun k hk => ?_⟩
  have hkp : 0 < freq k := zero_lt_one.trans_le (h1.trans hk)
  have hk₀ : k ≠ 0 := by
    intro e
    rw [e, freq_zero] at hkp
    exact lt_irrefl _ hkp
  have h4 : (4:ℝ) ≤ freq k ^ (2 - α) := by
    have hh := Real.rpow_le_rpow (by positivity : 0 ≤ (4:ℝ) ^ (2 - α)⁻¹)
      (((le_max_right _ _).trans hn.le).trans hk) hδ.le
    rw [← Real.rpow_mul (by norm_num : 0 ≤ (4:ℝ)), inv_mul_cancel₀ hδ.ne', Real.rpow_one] at hh
    exact hh
  rw [symbol_eq_freq _ hk₀, show α - 2 = -(2 - α) by ring, Real.rpow_neg hkp.le, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) h4

/-- n is the determinant of the test triad. The squared radii of the two
large modes differ by 2n+1. -/
private theorem large_weight_gap (m : ℕ) {x n : ℝ} (hn : 1 ≤ n) (hx : x = 1 + 2 * n^2) :
    m * x^m ≤ n * ((x + 2 * n + 1)^m - x^m) := by
  have hx₀ : 0 ≤ x := by rw [hx]; positivity
  have hbase : x ≤ n * (2 * n + 1) := by rw [hx]; linarith
  have hA : x ≤ x + 2 * n + 1 := by linarith
  induction m with
  | zero => simp
  | succ m ih =>
    have h₁ := mul_le_mul hA ih (by positivity) (hx₀.trans hA)
    have h₂ := mul_le_mul_of_nonneg_right hbase (pow_nonneg hx₀ m)
    rw [pow_succ, pow_succ, Nat.cast_succ]
    linarith only [h₁,h₂]

private theorem high_difference {α n : ℝ} (hl : 1 < α) (hu : α < 2)
    {p q r : Mode} (h : p + q + r = 0) (hp : freq p = 1) (hn : 1 ≤ n)
    (hqn : n ≤ freq q) (hqr : freq q ≤ freq r) :
    n * (symbol α q - symbol α r) ≤ symbol α r := by
  have hq := zero_lt_one.trans_le (hn.trans hqn)
  have hr := hq.trans_le hqr
  have hq₀ : q ≠ 0 := by
    intro e
    rw [e, freq_zero] at hq
    exact lt_irrefl _ hq
  have hr₀ : r ≠ 0 := by
    intro e
    rw [e, freq_zero] at hr
    exact lt_irrefl _ hr
  have hgap : freq r - freq q ≤ 1 := by
    rw [eq_neg_of_add_eq_zero_right h, freq_neg]
    linarith only [hp, freq_add_le p q]
  have hδ := sub_nonneg.mpr hu.le
  have hδ' : 2 - α ≤ 1 := by linarith
  rw [symbol_eq_freq α hq₀, symbol_eq_freq α hr₀, show α - 2 = -(2 - α) by ring]
  refine (mul_le_mul_of_nonneg_right hqn
    (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hq hqr (neg_nonpos.mpr hδ)))).trans ?_
  refine (radial_difference_le hδ hδ' hq hr).trans ?_
  rw [Real.rpow_neg hr.le, ← one_div]
  exact div_le_div_of_nonneg_right
    (by nlinarith only [mul_le_mul_of_nonneg_right hδ' (sub_nonneg.mpr hqr), hgap]) (Real.rpow_nonneg hr.le _)

end Triad

/-- For any positive integral Sobolev order and any exponent strictly
between one and two, take (1,0), (n,n), and (−n−1,−n). Choosing n large
relative to the exponent forces the cycle to retain at least half the
order times the ordered weight, however large a frequency floor is imposed. -/
theorem cycle_nonuniform_at_two {α : ℝ} (hl : 1 < α) (hu : α < 2)
    {m : ℕ} (hm : 1 ≤ m) (N : ℝ) :
    ∃ p q r : Mode, p + q + r = 0 ∧ freq p = 1 ∧ N ≤ freq q ∧
      freq p ≤ freq q ∧ freq q ≤ freq r ∧
      (m : ℝ) / 2 * freq p ^ α * hsWeight m q ≤ cycle α m p q r := by
  obtain ⟨n, hn, hN, hs⟩ := Triad.large_radius hu N
  let p : Mode := (1, 0)
  let q : Mode := (n, n)
  let r : Mode := -(p + q)
  have h : p + q + r = 0 := add_neg_cancel _
  have hp : freq p = 1 := by simp [p, freq]
  have hw : wedge p q = n := by simp [p, q, wedge]
  have hs₁ : symbol α p = 1 := by simp [p, symbol]
  have hq : freq q ^ 2 = 2 * (n : ℝ)^2 := by
    rw [freq_sq]
    simp only [q, Int.cast_natCast]
    ring
  have hr : 1 + freq r ^ 2 = (1 + freq q ^ 2) + 2 * n + 1 := by
    rw [freq_sq, hq]
    simp only [r, p, q, Prod.fst_neg, Prod.snd_neg, Prod.fst_add, Prod.snd_add, Int.cast_neg,
      Int.cast_add, Int.cast_one, Int.cast_zero, Int.cast_natCast]
    ring
  have hqn : (n:ℝ) ≤ freq q := by
    apply le_of_sq_le_sq _ (freq_nonneg _)
    rw [hq]
    linarith [sq_nonneg (n:ℝ)]
  have hpq : freq p ≤ freq q := hp.trans_le (hn.trans hqn)
  have hqr : freq q ≤ freq r := by
    apply le_of_sq_le_sq _ (freq_nonneg _)
    linarith only [hr, hn]
  refine ⟨p, q, r, h, hp, hN.trans hqn, hpq, hqr, ?_⟩
  have hgap : m * hsWeight m q ≤ wedge p q * (hsWeight m r - hsWeight m q) := by
    rw [hsWeight, hsWeight, hw, hr]
    exact Triad.large_weight_gap m hn (congrArg (1 + ·) hq)
  have hweight := Triad.weight_nonneg m q
  have hslo : 3/4 ≤ symbol α p - symbol α q := by linarith only [hs₁, hs q hqn]
  have hlow := mul_le_mul hgap hslo (by norm_num)
    ((mul_nonneg (Nat.cast_nonneg m) hweight).trans hgap)
  have hhi : wedge p q * (symbol α q - symbol α r) ≤ 1 / 4 := by
    rw [hw]
    exact (Triad.high_difference hl hu h hp hn hqn hqr).trans (hs r (hqn.trans hqr))
  have hhigh := mul_le_mul hhi (sub_le_self (hsWeight m q) (Triad.weight_nonneg m p))
    (sub_nonneg.mpr (Triad.weight_le m hpq)) (by norm_num)
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  rw [cycle, hp, Real.one_rpow]
  linarith only [hlow, hhigh, mul_le_mul_of_nonneg_right hm' hweight]

/-- No prefactor tending to zero at two controls these pointwise
coefficients without changing the Sobolev weights. -/
theorem cycle_no_vanishing_prefactor {m : ℕ} (hm : 1 ≤ m) {c : ℝ → ℝ}
    (hc : Tendsto c (𝓝[<] 2) (𝓝 0)) :
    ¬ ∀ᶠ α : ℝ in 𝓝[<] 2, ∀ p q r : Mode, p + q + r = 0 → freq p = 1 →
        freq p ≤ freq q → freq q ≤ freq r →
        |cycle α m p q r| ≤ c α * freq p ^ α * hsWeight m q := by
  intro h
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  have hα : ∀ᶠ α : ℝ in 𝓝[<] 2, α ∈ Set.Ioo 1 2 := Ioo_mem_nhdsLT (by norm_num)
  obtain ⟨α,hα',hc',h'⟩ := (hα.and ((hc.eventually (gt_mem_nhds
    (by positivity : (0:ℝ) < (m : ℝ) / 2))).and h)).exists
  obtain ⟨p,q,r,he,hp,_,hpq,hqr,hl⟩ := cycle_nonuniform_at_two hα'.1 hα'.2 hm 1
  have hb := hl.trans ((le_abs_self _).trans (h' p q r he hp hpq hqr))
  rw [hp, Real.one_rpow, mul_one, mul_one] at hb
  have hw : 0 < hsWeight m q := by unfold hsWeight; positivity
  exact (not_le_of_gt (mul_lt_mul_of_pos_right hc' hw)) hb

end GsqgSingular
