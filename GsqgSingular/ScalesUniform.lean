/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.ScalesTails

@[expose] public section

/-!
# Bounds uniform from the first layer

This section uses one lower threshold on the base for the entire
cascade. Amplitude tails are bounded uniformly in the truncation and
in the starting layer.
-/

noncomputable section

open Filter
open scoped Topology
namespace GsqgSingular.Scales

variable {b c : ℝ}

/-- A sufficiently large first scale ensures any eventual single-scale
inequality simultaneously at every subsequent index. -/
theorem eventually_all_L {P : ℝ → Prop} (h : ∀ᶠ x in atTop, P x) :
    ∀ᶠ y in (atTop : Filter ℝ), ∀ i, P (L y i) := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp h
  filter_upwards [eventually_gt_atTop 0, Real.tendsto_exp_atTop.eventually_ge_atTop A]
    with y hy h₀
  intro i
  apply hA
  have h₁ := (L_strictMono hy).monotone (Nat.zero_le i)
  rw [L_zero] at h₁
  exact h₀.trans h₁

theorem log_L_ge_base (hb : 0 < b) (i : ℕ) : b ≤ Real.log (L b i) := by
  have h := Real.log_le_log (L_pos b 0) ((L_strictMono hb).monotone (Nat.zero_le i))
  simpa only [L_zero, Real.log_exp] using h

theorem L_double (hb : 4 ≤ b) (i : ℕ) : 2 * L b i ≤ L b (i+1) := by
  have h₀ : 0 < b := lt_of_lt_of_le (by norm_num) hb
  rw [← Real.log_le_log_iff (mul_pos (by norm_num) (L_pos _ _)) (L_pos _ _),
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (L_pos _ _).ne', log_L_succ]
  linarith only [hb, log_L_ge_base h₀ i,
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem amplitude_step (hb : 4 ≤ b) (hc : 0 < c) (h₀ : 1 ≤ c * L b 0) (i : ℕ) :
    Real.exp (-c * L b (i+1)) ≤ 1/2 * Real.exp (-c * L b i) := by
  have hb' : 0 < b := lt_of_lt_of_le (by norm_num) hb
  have h₁ := h₀.trans (mul_le_mul_of_nonneg_left
    ((L_strictMono hb').monotone (Nat.zero_le i)) hc.le)
  have h₂ : 2 ≤ Real.exp (c * L b i) := by
    linarith only [h₁, Real.add_one_le_exp (c * L b i)]
  have h₃ : 2 * Real.exp (-c * L b (i+1)) ≤ Real.exp (-c * L b i) := by
    refine (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (L_double hb i) hc.le]
  linarith only [h₃]

theorem amplitude_geometric (hb : 4 ≤ b) (hc : 0 < c) (h₀ : 1 ≤ c * L b 0) (i k : ℕ) :
    Real.exp (-c * L b (i+k)) ≤ (1/2)^k * Real.exp (-c * L b i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    exact (amplitude_step hb hc h₀ (i+k)).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

theorem amplitude_tail (hb : 4 ≤ b) (hc : 0 < c) (h₀ : 1 ≤ c * L b 0) (i : ℕ) :
    (∑' k, Real.exp (-c * L b (i+k))) ≤ 2 * Real.exp (-c * L b i) := by
  have hs := hasSum_geometric_two.mul_right (Real.exp (-c * L b i))
  have hf := hs.summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
    (amplitude_geometric hb hc h₀ i)
  exact (hf.tsum_le_tsum (amplitude_geometric hb hc h₀ i) hs.summable).trans_eq hs.tsum_eq

theorem amplitude_finite (hb : 4 ≤ b) (hc : 0 < c) (h₀ : 1 ≤ c * L b 0)
    (i : ℕ) (s : Finset ℕ) :
    ∑ k ∈ s, Real.exp (-c * L b (i+k)) ≤ 2 * Real.exp (-c * L b i) := by
  have hs := hasSum_geometric_two.mul_right (Real.exp (-c * L b i))
  exact (Finset.sum_le_sum (fun k _ => amplitude_geometric hb hc h₀ i k)).trans
    ((hs.summable.sum_le_tsum s (fun _ _ => by positivity)).trans_eq hs.tsum_eq)

theorem amplitude_uniform (hc : 0 < c) :
    ∀ᶠ y in (atTop : Filter ℝ), ∀ i, ∀ s : Finset ℕ,
      ∑ k ∈ s, Real.exp (-c * L y (i+k)) ≤ 2 * Real.exp (-c * L y i) := by
  filter_upwards [eventually_ge_atTop 4,
    (Real.tendsto_exp_atTop.const_mul_atTop hc).eventually_ge_atTop 1] with y hy h₀
  exact amplitude_finite hy hc (by rw [L_zero]; exact h₀)

private theorem negligible_power {p q : ℝ} (hq : q < p) :
    Tendsto (fun x : ℝ => x ^ q / x ^ p) atTop (𝓝 0) := by
  refine (tendsto_rpow_neg_atTop (sub_pos.mpr hq)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [neg_sub, Real.rpow_sub hx]

/-- Absorb fixed polynomial, logarithmic and lower exponential costs at all
layers simultaneously, independent of the truncation parameter. -/
theorem uniform_log_cost {p q ε : ℝ} (hp : 0 < p) (hq : q < p) (hε : 0 < ε)
    (A B C D : ℝ) :
    ∀ᶠ y in (atTop : Filter ℝ), ∀ i, A + B * Real.log (L y i) +
      C * Real.log (L y i)^2 + D * L y i ^ q ≤ ε * L y i ^ p := by
  have ha : Tendsto (fun x : ℝ => A / x ^ p) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hp)
  have hb := (isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero.const_mul B
  have hc := (isLittleO_log_rpow_rpow_atTop 2 hp).tendsto_div_nhds_zero.const_mul C
  have hd := (negligible_power hq).const_mul D
  have h : Tendsto (fun x : ℝ => (A + B * Real.log x +
      C * Real.log x^2 + D * x ^ q) / x ^ p) atTop (𝓝 0) := by
    simpa only [add_div, mul_div_assoc, Real.rpow_two, mul_zero, add_zero]
      using ((ha.add hb).add hc).add hd
  refine eventually_all_L (P := fun x =>
    A + B * Real.log x + C * Real.log x^2 + D * x ^ q ≤ ε * x ^ p) ?_
  filter_upwards [h.eventually (gt_mem_nhds hε), eventually_gt_atTop 0] with x hx hx₀
  exact ((div_lt_iff₀ (Real.rpow_pos_of_pos hx₀ p)).mp hx).le

/-- A tail relative to a preceding exponential lower bound. -/
theorem relative_amplitude {d : ℝ} (hc : 0 < c) (hd : d < c) (D : ℝ) :
    ∀ᶠ y in (atTop : Filter ℝ), ∀ i, ∀ s : Finset ℕ,
      Real.exp (D * L y i) * (∑ k ∈ s, Real.exp (-c * L y (i+1+k))) ≤
        Real.exp (-d * L y (i+1)) := by
  have h := uniform_log_cost (p := 5/4) (q := 1) (by norm_num) (by norm_num)
    (sub_pos.mpr hd) (Real.log 2) 0 0 D
  filter_upwards [amplitude_uniform hc, h] with y hy hz
  intro i s
  refine (mul_le_mul_of_nonneg_left (hy (i+1) s) (Real.exp_pos _).le).trans ?_
  have hi := hz i
  simp only [zero_mul, add_zero, Real.rpow_one, ← L_succ] at hi
  rw [← Real.log_le_log_iff (mul_pos (Real.exp_pos _)
    (mul_pos (by norm_num) (Real.exp_pos _))) (Real.exp_pos _),
    Real.log_mul (Real.exp_pos _).ne' (mul_pos (by norm_num : (0:ℝ) < 2) (Real.exp_pos _)).ne',
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (Real.exp_pos _).ne']
  simp only [Real.log_exp]
  linarith only [hi]

/-- The horizontal support radius of a child, divided by the width of its
parent. This covers the choice D = α/100 and C = 1000. -/
theorem support_nesting (D C : ℝ) :
    ∀ᶠ y in (atTop : Filter ℝ), ∀ i,
      Real.exp (D * Real.sqrt (L y (i+1))) * Q y (i+2) ^ C * w y (i+1) / w y i ≤
        Real.exp (-(4/5) * L y (i+1) ^ (9/10 : ℝ)) := by
  have h₁ := uniform_log_cost (p := 9/8) (q := 9/10) (ε := 1/10)
    (by norm_num) (by norm_num) (by norm_num) 0 0 0 1
  have h₂ := uniform_log_cost (p := 9/8) (q := 5/8) (ε := 1/10)
    (by norm_num) (by norm_num) (by norm_num) 0 0 (C * (25/16)^2) D
  filter_upwards [h₁, h₂] with y hy hz
  intro i
  have hq := Real.rpow_pos_of_pos (Q_pos y (i+2)) C
  have hδ := mul_pos (mul_pos (Real.exp_pos (D * Real.sqrt (L y (i+1)))) hq)
    (w_pos y (i+1))
  rw [← Real.log_le_log_iff (div_pos hδ (w_pos y i)) (Real.exp_pos _),
    Real.log_div hδ.ne' (w_pos _ _).ne',
    Real.log_mul (mul_pos (Real.exp_pos _) hq).ne' (w_pos _ _).ne',
    Real.log_mul (Real.exp_pos _).ne' hq.ne', Real.log_rpow (Q_pos _ _),
    log_Q, log_L_succ, log_L_succ, log_w, log_w, Real.log_exp, Real.log_exp,
    Real.sqrt_eq_rpow, L_succ, ← Real.rpow_mul (L_pos _ _).le,
    ← Real.rpow_mul (L_pos _ _).le,
    show (5/4 : ℝ) * (1/2) = 5/8 by norm_num,
    show (5/4 : ℝ) * (9/10) = 9/8 by norm_num]
  linarith only [hy i, hz i]

end GsqgSingular.Scales
