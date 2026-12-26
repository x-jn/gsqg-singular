/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.ScalesLimit

@[expose] public section

/-!
# Summation at arbitrary fixed orders

A positive factor with logarithm little-o of Lᵖ can be absorbed by
an arbitrarily small fixed part of an exponential cutoff at that scale.
The construction allows fixed shifts of the index and arbitrary real
powers. Constants may depend on the base, shifts and powers.
-/

noncomputable section

open Filter
open scoped Topology
namespace GsqgSingular.Scales

variable {b p q c : ℝ} {f g : ℕ → ℝ}

def Subexponential (b p : ℝ) (f : ℕ → ℝ) : Prop :=
  (∀ i, 0 < f i) ∧ Tendsto (fun i => Real.log (f i) / L b i ^ p) atTop (𝓝 0)

theorem Subexponential.mul (hf : Subexponential b p f) (hg : Subexponential b p g) :
    Subexponential b p (fun i => f i * g i) := by
  refine ⟨fun i => mul_pos (hf.1 i) (hg.1 i), ?_⟩
  simp_rw [Real.log_mul (hf.1 _).ne' (hg.1 _).ne', add_div]
  simpa only [add_zero] using hf.2.add hg.2

theorem Subexponential.rpow (hf : Subexponential b p f) (m : ℝ) :
    Subexponential b p (fun i => f i ^ m) := by
  refine ⟨fun i => Real.rpow_pos_of_pos (hf.1 i) m, ?_⟩
  simp_rw [Real.log_rpow (hf.1 _) _, mul_div_assoc]
  simpa only [mul_zero] using hf.2.const_mul m

theorem Subexponential.pow (hf : Subexponential b p f) (m : ℕ) :
    Subexponential b p (fun i => f i ^ m) := by
  simpa only [Real.rpow_natCast] using hf.rpow m

theorem Subexponential.inv (hf : Subexponential b p f) :
    Subexponential b p (fun i => (f i)⁻¹) := by
  simpa only [Real.rpow_neg_one] using hf.rpow (-1)

theorem Subexponential.div (hf : Subexponential b p f) (hg : Subexponential b p g) :
    Subexponential b p (fun i => f i / g i) := by
  simpa only [div_eq_mul_inv] using hf.mul hg.inv

theorem Subexponential.const (hb : 0 < b) (hp : 0 < p) (hc : 0 < c) :
    Subexponential b p (fun _ => c) :=
  ⟨fun _ => hc, tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hp).comp (tendsto_L hb))⟩

theorem Subexponential.scale_L (hb : 0 < b) (hp : 0 < p) (k : ℕ) :
    Subexponential b p (fun i => L b (i+k)) := by
  refine ⟨fun _ => L_pos _ _, ?_⟩
  simp_rw [log_L_add, mul_div_assoc]
  simpa only [Function.comp_def, mul_zero] using
    (((isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero.comp
      (tendsto_L hb)).const_mul ((5/4 : ℝ)^k))

theorem Subexponential.scale_Q (hb : 0 < b) (hp : 0 < p) (k : ℕ) :
    Subexponential b p (fun i => Q b (i+k)) := by
  refine ⟨fun _ => Q_pos _ _, ?_⟩
  simp_rw [log_Q, log_L_add, mul_pow, mul_div_assoc]
  simpa only [Function.comp_def, mul_zero, Real.rpow_two] using
    (((isLittleO_log_rpow_rpow_atTop 2 hp).tendsto_div_nhds_zero.comp
      (tendsto_L hb)).const_mul (((5/4 : ℝ)^k)^2))

theorem Subexponential.scale_H (hb : 0 < b) (hp : 0 < p) (k : ℕ) :
    Subexponential b p (fun i => H b (i+k)) := by
  refine ⟨fun _ => H_pos _ _, ?_⟩
  have h₁ := (Subexponential.scale_Q hb hp k).2
  have h₂ : Tendsto (fun i => b^2 / L b i ^ p) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hp).comp (tendsto_L hb))
  simp_rw [log_H, mul_div_assoc, sub_div, ← log_Q]
  simpa only [sub_zero, mul_zero] using (h₁.sub h₂).const_mul (25/9 : ℝ)

/-- A power of L in the exponent is allowed if its order is smaller
than the order of the exponential cutoff. -/
theorem Subexponential.exp_power (hb : 0 < b) (h : q < p) (D : ℝ) :
    Subexponential b p (fun i => Real.exp (D * L b i ^ q)) := by
  refine ⟨fun _ => Real.exp_pos _, ?_⟩
  simp_rw [Real.log_exp, mul_div_assoc]
  simpa only [Function.comp_def, neg_sub, Real.rpow_sub (L_pos _ _), mul_zero] using
    (((tendsto_rpow_neg_atTop (sub_pos.mpr h)).comp (tendsto_L hb)).const_mul D)

theorem Subexponential.scale_w (hb : 0 < b) (k : ℕ)
    (h : (5/4 : ℝ)^k * (9/10) < p) :
    Subexponential b p (fun i => w b (i+k)) := by
  simpa only [w, L_add, ← Real.rpow_mul (L_pos _ _).le, neg_one_mul] using
    Subexponential.exp_power hb h (-1)

theorem log_L_linear (hb : 0 < b) (i : ℕ) :
    (i : ℝ) * b / 4 ≤ Real.log (L b i) := by
  rw [log_L]
  have h := one_add_mul_sub_le_pow (by norm_num : (-1:ℝ) ≤ 5/4) i
  linarith only [hb, mul_le_mul_of_nonneg_right h hb.le]

/-- Explicit geometric majorant valid from index zero. -/
theorem exp_power_le_geometric (hb : 0 < b) (hp : 0 < p) (hc : 0 < c) (i : ℕ) :
    Real.exp (-c * L b i ^ p) ≤ Real.exp (-(c*p*b/4)) ^ i := by
  rw [← Real.exp_natCast_mul, Real.exp_le_exp]
  have h₁ : (i : ℝ) * b / 4 * p ≤ L b i ^ p := by
    rw [Real.rpow_def_of_pos (L_pos _ _)]
    exact (mul_le_mul_of_nonneg_right (log_L_linear hb i) hp.le).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  linarith only [mul_le_mul_of_nonneg_left h₁ hc.le]

theorem summable_exp_power (hb : 0 < b) (hp : 0 < p) (hc : 0 < c) :
    Summable (fun i => Real.exp (-c * L b i ^ p)) :=
  (summable_geometric_of_lt_one (Real.exp_pos (-(c*p*b/4))).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))).of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
      (exp_power_le_geometric hb hp hc)

theorem Subexponential.eventually_le (hf : Subexponential b p f) (hc : 0 < c) :
    ∀ᶠ i in atTop, f i ≤ Real.exp (c * L b i ^ p) := by
  filter_upwards [hf.2.eventually (gt_mem_nhds hc)] with i hi
  rw [← Real.log_le_log_iff (hf.1 i) (Real.exp_pos _), Real.log_exp]
  exact (div_lt_iff₀ (Real.rpow_pos_of_pos (L_pos b i) p)).mp hi |>.le

theorem Subexponential.absorb (hf : Subexponential b p f) {d : ℝ} (hd : d < c) :
    ∀ᶠ i in atTop, f i * Real.exp (-c * L b i ^ p) ≤ Real.exp (-d * L b i ^ p) := by
  filter_upwards [hf.eventually_le (sub_pos.mpr hd)] with i hi
  refine (mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem Subexponential.summable (hf : Subexponential b p f)
    (hb : 0 < b) (hp : 0 < p) (hc : 0 < c) :
    Summable (fun i => f i * Real.exp (-c * L b i ^ p)) := by
  refine (summable_exp_power hb hp (half_pos hc)).of_norm_bounded_eventually_nat ?_
  filter_upwards [hf.absorb (half_lt_self hc)] with i hi
  rw [Real.norm_of_nonneg (mul_pos (hf.1 i) (Real.exp_pos _)).le]
  exact hi

theorem Subexponential.summable_exp {f : ℕ → ℝ} (hf : Subexponential b 1 f)
    (hb : 0 < b) (hc : 0 < c) :
    Summable (fun i => f i * Real.exp (-c * L b i)) := by
  simpa only [Real.rpow_one] using hf.summable hb zero_lt_one hc

/-- Arbitrary real orders of the main factors. The losses in the width may
be arbitrarily large at fixed order, with no uniformity in that order. -/
theorem summable_mixed (hb : 0 < b) (hc : 0 < c) (m A B k : ℝ) :
    Summable (fun i => L b (i+1) ^ m * Q b (i+1) ^ A * H b (i+1) ^ B *
      ((w b i)⁻¹) ^ k * Real.exp (-c * L b i)) := by
  have hw : Subexponential b 1 (w b) :=
    Subexponential.scale_w hb 0 (by norm_num)
  exact (((((Subexponential.scale_L hb zero_lt_one 1).rpow m).mul
    ((Subexponential.scale_Q hb zero_lt_one 1).rpow A)).mul
    ((Subexponential.scale_H hb zero_lt_one 1).rpow B)).mul
    (hw.inv.rpow k)).summable_exp hb hc

theorem summable_initial (hb : 0 < b) (hc : 0 < c) (m : ℝ) :
    Summable (fun i => Real.exp (-c * L b i + m * L b i ^ (9/10 : ℝ))) := by
  simp_rw [Real.exp_add, mul_comm (Real.exp (-c * _))]
  exact (Subexponential.exp_power (p := 1) hb (by norm_num) m).summable_exp hb hc

theorem summable_initial_width (hb : 0 < b) (hc : 0 < c) (m : ℕ) :
    Summable (fun i => (w b i)⁻¹ ^ m * Real.exp (-c * L b i)) := by
  have hw : Subexponential b 1 (w b) :=
    Subexponential.scale_w hb 0 (by norm_num)
  exact (hw.inv.pow m).summable_exp hb hc

/-- The regular-prefix majorant. Index `i` is the grandparent. The
factor exp(D Lᵢ) accommodates stretching at the preceding level. -/
theorem summable_prefix (hb : 0 < b) (hc : 0 < c) (C D : ℝ) (m : ℕ) :
    Summable (fun i => Q b (i+2) ^ C * ((w b (i+1))⁻¹)^m *
      Real.exp (D * L b i) * Real.exp (-c * L b (i+1))) := by
  have hp : (0:ℝ) < 5/4 := by norm_num
  have hw : Subexponential b (5/4) (fun i => w b (i+1)) :=
    Subexponential.scale_w hb 1 (by norm_num)
  have he : Subexponential b (5/4) (fun i => Real.exp (D * L b i)) := by
    simpa only [Real.rpow_one] using
      Subexponential.exp_power hb (by norm_num : (1:ℝ) < 5/4) D
  have hf := (((Subexponential.scale_Q hb hp 2).rpow C).mul (hw.inv.pow m)).mul he
  simpa only [← L_succ] using hf.summable hb hp hc

/-- The sum for all times gains a positive power of the parent width. -/
theorem summable_holder (hb : 0 < b) {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    Summable (fun i => Q b (i+1) ^ C * H b (i+1) * w b i ^ ε) := by
  have hp : (0:ℝ) < 9/10 := by norm_num
  have he (i : ℕ) : w b i ^ ε = Real.exp (-ε * L b i ^ (9/10 : ℝ)) := by
    rw [Real.rpow_def_of_pos (w_pos _ _), log_w]
    congr 1
    ring
  simp_rw [he]
  exact (((Subexponential.scale_Q hb hp 1).rpow C).mul
    (Subexponential.scale_H hb hp 1)).summable hb hp hε

theorem summable_window_tail (hb : 0 < b) (hc : 0 < c) :
    Summable (fun i => H b (i+1) * Real.exp (-c * L b i)) :=
  (Subexponential.scale_H hb zero_lt_one 1).summable_exp hb hc

theorem summable_velocity_tail (hb : 0 < b) (hc : 0 < c) (C : ℝ) :
    Summable (fun i => Q b (i+1) ^ C * H b (i+1) * Real.exp (-c * L b i)) :=
  (((Subexponential.scale_Q hb zero_lt_one 1).rpow C).mul
    (Subexponential.scale_H hb zero_lt_one 1)).summable_exp hb hc

/-- The support radius of a child tends to zero even with arbitrary fixed
orders in the square-root exponential and logarithmic factors. -/
theorem summable_support (hb : 0 < b) (D C : ℝ) :
    Summable (fun i => Real.exp (D * Real.sqrt (L b i)) * Q b (i+1) ^ C * w b i) := by
  have hp : (0:ℝ) < 9/10 := by norm_num
  have hf := (Subexponential.exp_power hb (by norm_num : (1:ℝ)/2 < 9/10) D).mul
    ((Subexponential.scale_Q hb hp 1).rpow C)
  simpa only [w, Real.sqrt_eq_rpow, neg_one_mul] using hf.summable hb hp zero_lt_one

theorem tendsto_Q_div_exp_sqrt (hb : 0 < b) (hc : 0 < c) (C : ℝ) :
    Tendsto (fun i => Q b (i+1) ^ C / Real.exp (c * Real.sqrt (L b i))) atTop (𝓝 0) := by
  have hp : (0:ℝ) < 1/2 := by norm_num
  have hf := ((Subexponential.scale_Q hb hp 1).rpow C).summable hb hp hc
  simpa only [div_eq_mul_inv, Real.sqrt_eq_rpow, neg_mul, Real.exp_neg]
    using hf.tendsto_atTop_zero

end GsqgSingular.Scales
