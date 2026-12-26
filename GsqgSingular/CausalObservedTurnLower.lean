/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedAxisRate

@[expose] public section

/-!
# Comparable deviations on a fixed sequence of times

A common, slightly earlier time works for every allowed strip frequency.
The power 42 places it before the joining clock and leaves the same
square-root logarithmic modulus as the frequency-dependent power 41.
-/

noncomputable section
open Set Filter Real
open scoped Topology
namespace GsqgSingular.Causal.Observed.Turn
open Scales FrameChain

variable {b K κ C c τ : ℝ} {n i : ℕ} {y : ℕ → Stage b}

def sample (b : ℝ) (i : ℕ) := T b - window b 42 (i+1)

theorem remaining (b : ℝ) (i : ℕ) : T b - sample b i = window b 42 (i+1) :=
  sub_sub_cancel _ _

theorem sample_tendsto (hb : 0 < b) : Tendsto (sample b) atTop (𝓝[<] (T b)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall (fun i =>
    sub_lt_self _ (window_pos b 42 (i+1)))⟩
  change Tendsto (fun i => T b - window b 42 (i+1)) atTop (𝓝 (T b))
  simpa only [Function.comp_def,sub_zero] using
    (tendsto_const_nhds (x := T b)).sub ((tendsto_window hb 42).comp (tendsto_add_atTop_nat 1))

theorem sample_mem (hb : 0 < b) : ∀ᶠ i in atTop, sample b i ∈ Icc 0 (T b) := by
  filter_upwards [((tendsto_window hb 42).comp (tendsto_add_atTop_nat 1)).eventually
    (gt_mem_nhds (T_pos b))] with i hi
  exact ⟨sub_nonneg.mpr hi.le,sub_le_self _ (window_pos _ _ _).le⟩

theorem sample_modulus (hb : 0 < b) :
    ∀ᶠ i in atTop, modulus (T b - sample b i) ≤ Real.exp (20*exponent)*size b (i+1) := by
  filter_upwards [((tendsto_log_L hb).comp (tendsto_add_atTop_nat 1)).eventually_ge_atTop
    (20+b^2)] with i hi
  let x := Real.log (L b (i+1))
  have hx : 20+b^2 ≤ x := hi
  let r := Real.log (window b 42 (i+1))⁻¹
  have hr : r = (25/9)*(x^2-b^2)-42*x := by
    unfold r x
    rw [Real.log_inv,log_window,log_H]
    ring
  have hy : 5/3*x-20 ≤ √r := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    have hl : (5/3*x-20)^2 ≤ r := by linarith only [hx,hr,sq_nonneg b]
    rw [Real.sq_sqrt ((sq_nonneg _).trans hl)]
    exact hl
  rw [remaining,modulus,size,inv_pow,← Real.exp_log (pow_pos (L_pos _ _) _),← Real.exp_neg,
    ← Real.exp_add,Real.exp_le_exp,Real.log_pow]
  change -exponent*√r ≤ 20*exponent + -(↑(39:ℕ)*x)
  unfold exponent
  push_cast
  linarith only [hy]

theorem sample_cost (hb : 0 < b) (hC : 0 < C) (hk : 0 < κ) :
    ∀ᶠ i in atTop, 8*((Q b (i+1))⁻¹)^480 + 2*(C*H b i)*window b 42 (i+1) ≤
      κ/4*size b (i+1) := by
  filter_upwards [((tendsto_log_L hb).comp (tendsto_add_atTop_nat 1)).eventually_ge_atTop 82,
    ((tendsto_L hb).comp (tendsto_add_atTop_nat 1)).eventually_ge_atTop ((8+2*C)/(κ/4))]
    with i hi he
  have hx : 82 ≤ Real.log (L b (i+1)) := hi
  have hx' : 1 ≤ L b (i+1) := by
    rw [← Real.log_le_log_iff zero_lt_one (L_pos _ _),Real.log_one]
    linarith
  have hL := L_pos b (i+1)
  have hQ := Q_pos b (i+1)
  have h₀ : L b (i+1)^82 ≤ Q b (i+1) := by
    rw [← Real.log_le_log_iff (by positivity) hQ,Real.log_pow,log_Q]
    push_cast
    nlinarith
  have h₁ : (Q b (i+1))⁻¹ ^ 480 ≤ (L b (i+1))⁻¹ ^ 40 := by
    have hQ' : 1 ≤ Q b (i+1) := (one_le_pow₀ hx').trans h₀
    rw [inv_pow,inv_pow,← one_div,← one_div]
    exact one_div_le_one_div_of_le (by positivity) ((pow_le_pow_right₀ hx' (by norm_num : 40 ≤ (82:ℕ))).trans
      (h₀.trans (le_self_pow₀ hQ' (by norm_num))))
  have h₂ : H b i * window b 42 (i+1) ≤ (L b (i+1))⁻¹ ^ 40 := by
    have hH := H_pos b i
    rw [window,H_succ,show L b (i+1)^(42:ℝ) = L b (i+1)^(42:ℕ) by
        simpa only [Nat.cast_ofNat] using Real.rpow_natCast (L b (i+1)) 42,
      ← mul_div_assoc,inv_pow,← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h₀ hH.le]
  have h₃ : (8+2*C)*(L b (i+1))⁻¹ ≤ κ/4 := by
    rw [← div_eq_mul_inv,div_le_iff₀ hL]
    exact (div_le_iff₀' (by positivity : 0 < κ/4)).mp he
  unfold size
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hC.le,mul_le_mul_of_nonneg_right h₃
    (show 0 ≤ (L b (i+1))⁻¹^39 by positivity)]

private theorem five_points (a b c d e : Point) :
    ‖a - e‖ ≤ ‖a-b‖ + ‖b-c‖ + ‖c-d‖ + ‖d-e‖ := by
  simp only [← dist_eq_norm]
  linarith only [dist_triangle a b e,dist_triangle b c e,dist_triangle c d e]

theorem Steps.lower_bound (h : Steps b K κ n y) (hK : 0 < K) (hb : 8 ≤ b)
    (hi : i < n) (hm : (y i).admissible c C τ i) (ht : sample b i ∈ Icc 0 (T b))
    (htail : 2*K*size b (i+2) ≤ (κ/4)/2*size b (i+1))
    (hc : 8*((Q b (i+1))⁻¹)^480 + 2*(C*H b i)*window b 42 (i+1) ≤ κ/4*size b (i+1)) :
    κ/2*size b (i+1) ≤ ‖(y n).F.e (sample b i)-(y n).F.e (T b)‖ := by
  have hT : T b ∈ Icc 0 (T b) := right_mem_Icc.mpr (T_pos b).le
  obtain ⟨he,_⟩ := (h.2 i hi).2 _ ht (by
    rw [remaining, window, show L b (i+1)^(42:ℝ) = L b (i+1)^(42:ℕ) by
      simpa only [Nat.cast_ofNat] using Real.rpow_natCast (L b (i+1)) 42])
  have h₀ : κ*size b (i+1) ≤ ‖(y (i+1)).F.e (T b)-(y i).F.e (T b)‖ := (h.2 i hi).1.2
  have hd := speed hm ht hT
  rw [abs_sub_comm,remaining,abs_of_pos (window_pos _ _ _)] at hd
  have h₁ := h.tail hK hb hi le_rfl ht
  have h₂ := h.tail hK hb hi le_rfl hT
  let a := (y (i+1)).F.e (T b)
  let d := (y (i+1)).F.e (sample b i)
  have h₃ := five_points a ((y n).F.e (T b)) ((y n).F.e (sample b i)) d ((y i).F.e (T b))
  have h₄ := dist_triangle d ((y i).F.e (sample b i)) ((y i).F.e (T b))
  rw [norm_sub_rev a ((y n).F.e (T b)), norm_sub_rev ((y n).F.e (T b)) ((y n).F.e (sample b i))] at h₃
  simp only [a,d,dist_eq_norm] at h₃ h₄
  linarith only [he,h₀,hd,h₁,h₂,h₃,h₄,htail,hc]

theorem lower_rate {v : ℕ → ℝ → Point} {e : ℝ → Point} {N : ℕ → ℕ} {Y : ℕ → ℕ → Stage b}
    (hN : Tendsto N atTop atTop) (hb : 8 ≤ b)
    (hK : 0 < K) (hk : 0 < κ) (hC : 0 < C)
    (hs : ∀ n, Steps b K κ (N n) (Y n))
    (hm : ∀ n, ∀ i ≤ N n, (Y n i).admissible c C τ i)
    (hv : ∀ n, v n = (Y n (N n)).F.e)
    (he : TendstoUniformlyOn v e atTop (Icc 0 (T b))) :
    ∀ᶠ i in atTop, κ / 2 / Real.exp (20*exponent) * modulus (T b - sample b i) ≤
      ‖e (sample b i) - e (T b)‖ := by
  have hb₀ : 0 < b := by linarith
  have hr : Tendsto (fun x : ℝ => x^(1/4:ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have htail : ∀ᶠ i in atTop, 2*K*size b (i+2) ≤ (κ/4)/2*size b (i+1) := by
    filter_upwards [(hr.comp ((tendsto_L hb₀).comp (tendsto_add_atTop_nat 1))).eventually_ge_atTop
      (max 1 (4*K/(κ/4)))] with i hi
    have hh : max 1 (4*K/(κ/4)) ≤ L b (i+1)^(1/4:ℝ) := hi
    have hk' : 0 < κ/4 := by positivity
    have h₁ := (le_max_left _ _).trans hh
    have h₂ := (le_max_right _ _).trans hh
    have hL := L_pos b (i+1)
    have h₃ := h₂.trans (le_self_pow₀ h₁ (show (39:ℕ) ≠ 0 by norm_num))
    have h₄ : 2*K ≤ (κ/4)/2 * (L b (i+1) ^ (1/4:ℝ))^39 := by
      linarith only [(div_le_iff₀ hk').mp h₃]
    unfold size
    rw [L_succ,show (5/4:ℝ) = 1/4+1 by norm_num, Real.rpow_add_one hL.ne',
      inv_pow,inv_pow,mul_pow,← div_eq_mul_inv,← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity),← mul_assoc ((κ/4)/2)]
    exact mul_le_mul_of_nonneg_right h₄ (by positivity)

  filter_upwards [sample_mem hb₀,sample_modulus hb₀,sample_cost hb₀ hC hk,htail]
    with i ht hω hc hh
  refine le_trans (b := κ/2*size b (i+1)) ?_ ?_
  · refine (mul_le_mul_of_nonneg_left hω (by positivity : 0 ≤ κ / 2 / Real.exp (20*exponent))).trans_eq ?_
    rw [← mul_assoc,div_mul_cancel₀ _ (Real.exp_pos _).ne']
  refine ge_of_tendsto ((he.tendsto_at ht).sub (he.tendsto_at
    (right_mem_Icc.mpr (T_pos b).le))).norm ?_
  filter_upwards [hN.eventually_ge_atTop (i+1)] with n hi
  rw [hv]
  exact (hs n).lower_bound hK hb hi (hm n i (Nat.le_of_succ_le hi)) ht hh hc

end GsqgSingular.Causal.Observed.Turn
