/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LayerGrowth
public import GsqgSingular.ScalesUniform

@[expose] public section

/-!
# Rates and physical width separation on a finite row

The ratio to terminal stretch controls each rate. For adjacent widths
even the crude upper bound on the older stretch suffices. The exponent
9/8 gained from the next scale dominates the linear loss.
-/

noncomputable section
open Set Real Filter
namespace GsqgSingular.Causal.Observed
open Scales LayerScale

variable {b α first c C t β : ℝ} {g : Lengths} {n i : ℕ}

theorem rate_le (ha : 0 < α) (hu : α ≤ 2) (hg : Growth b c C n g) (hi : i ≤ n)
    (ht : t ∈ Icc 0 (T b)) : LayerScale.rate α b g i t ≤ 4 * H b i := by
  cases i with
  | zero => norm_num [LayerScale.rate]
  | succ j =>
    have hj : j ≤ n := by omega
    have hu' := hg.pos hj (right_mem_Icc.mpr (T_pos b).le)
    have hle := (div_le_iff₀ hu').mpr (hg.ratio j hj t (T b) ht.1 ht.2 le_rfl)
    have hr := (Real.rpow_le_rpow (div_pos (hg.pos hj ht) hu').le hle ha.le).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hu)
    rw [LayerScale.rate, mul_comm 4]
    exact mul_le_mul_of_nonneg_left (by norm_num at hr; exact hr) (H_pos _ _).le

theorem amplitude_rate (ha : 0 < α) (hu : α ≤ 2) (hf : 0 < first)
    (hg : Growth b c C n g) (hi : i ≤ n) (ht : t ∈ Icc 0 (T b)) :
    |LayerScale.amplitude α b first g i| * width b first g i t ^ (-α) ≤ 4 * H b i := by
  have ht' (j : ℕ) (hj : j < i) := hg.pos (hj.le.trans hi) (right_mem_Icc.mpr (T_pos b).le)
  rw [abs_of_pos (amplitude_pos hf ht'), clock α hf ht'
    (fun _ hj => hg.pos (hj.le.trans hi) ht)]
  exact rate_le ha hu hg hi ht

theorem amplitude_sum (ha : 0 < α) (hu : α ≤ 2) (hb : 1 ≤ b) (hf : 0 < first)
    (hg : Growth b c C n g) (hi : i ≤ n) (ht : t ∈ Icc 0 (T b)) :
    ∑ k ∈ Finset.range (i+1), |LayerScale.amplitude α b first g k| *
      width b first g k t ^ (-α) ≤ 8 * H b i := by
  refine le_trans (b := ∑ k ∈ Finset.range (i+1), 4 * H b k)
    (Finset.sum_le_sum fun k hk => amplitude_rate ha hu hf hg
      ((Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans hi) ht) ?_
  rw [← Finset.mul_sum]
  linarith only [H_sum_le hb i]

/-- Young velocity losses from the global derivative bound are paid using
one power of the ratio of widths. The factor two in U covers the two
coordinate derivatives. -/
def globalBound (b β : ℝ) (i : ℕ) : ℝ := 2 * Q b i ^ β

theorem one_le_globalBound (hβ : 0 ≤ β) (b : ℝ) (i : ℕ) : 1 ≤ globalBound b β i := by
  unfold globalBound
  linarith only [Real.one_le_rpow (one_le_Q b i) hβ]

private theorem raw_cost (b β : ℝ) (i : ℕ) :
    8 * H b i * globalBound b β i ≤ 16 * Q b i ^ (3+β) := by
  have hp := Q_pos b i
  unfold globalBound
  rw [Real.rpow_add hp, show (3:ℝ) = ↑(3:ℕ) by norm_num, Real.rpow_natCast]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (H_le_Q_cube b i) (by norm_num : (0:ℝ) ≤ 8))
    (by positivity : 0 ≤ 2 * Q b i ^ β)).trans_eq (by ring)

/-- Uniform in all truncations and all finite rows, with no estimate
relating the stretch of one row entry to that of the next. -/
theorem separated (C P β : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ {first c t : ℝ} {n : ℕ} {g : Lengths},
      L b 0 ^ (-P) ≤ first → Growth b c C n g → t ∈ Icc 0 (T b) →
      ∀ i < n, 8 * H b (i+1) * globalBound b β (i+1) *
        width b first g (i+1) t ≤ width b first g i t := by
  have h₀ := uniform_log_cost (p := 9/10) (q := 0) (ε := 1)
    (by norm_num) (by norm_num) (by norm_num) (log 32) P ((3+β) * (25/16)) 0
  have h₁ := uniform_log_cost (p := 9/8) (q := 1) (ε := 1)
    (by norm_num) (by norm_num) (by norm_num) (log 64) 0 ((3+β) * (25/16)^2) (C+1)
  filter_upwards [eventually_gt_atTop 0,h₀,h₁] with b hb h0 h1
  intro first c t n g hf hg ht i hi
  have hv := hg.pos hi.le ht
  have hv' : w b i / g i t ≤ 2 * w b i := by
    have hlow : 1 ≤ 2 * g i t := by
      rw [← hg.initial i hi.le]
      exact hg.ratio i hi.le 0 t le_rfl ht.1 ht.2
    exact (div_le_iff₀ hv).mpr ((le_mul_of_one_le_right (w_pos b i).le hlow).trans_eq (by ring))
  refine (mul_le_mul (raw_cost b β (i+1)) hv' (div_pos (w_pos b i) hv).le
    (by have := Q_pos b (i+1); positivity)).trans ?_
  cases i with
  | zero =>
    refine le_trans ?_ hf
    have hh := h0 0
    have hq := Q_pos b (0+1)
    rw [← Real.log_le_log_iff
      (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (Q_pos _ _) _))
        (mul_pos (by norm_num) (w_pos _ _))) (Real.rpow_pos_of_pos (L_pos _ _) _),
      log_mul (by positivity) (by have := w_pos b 0; positivity),
      log_mul (by norm_num) (Real.rpow_pos_of_pos (Q_pos _ _) _).ne',
      log_mul (by norm_num) (w_pos _ _).ne', log_rpow (Q_pos _ _), log_rpow (L_pos _ _),
      log_w, log_Q, log_L_succ]
    have hl : log 32 = log 16 + log 2 := by
      rw [← log_mul (by norm_num) (by norm_num)]
      norm_num
    linarith only [hh, hl]
  | succ j =>
    have hj : j ≤ n := by omega
    have hgi := hg.pos hj ht
    rw [width_succ, le_div_iff₀ hgi]
    refine (mul_le_mul_of_nonneg_left (hg.upper hj ht)
      (by have := Q_pos b (j+1+1); have := w_pos b (j+1); positivity)).trans ?_
    have hh := h1 j
    rw [Real.rpow_one] at hh
    have hl : L b j ^ (9/10:ℝ) ≤ L b j :=
      Real.rpow_le_self_of_one_le (one_lt_L hb j).le (by norm_num)
    have he : log 64 = log 16 + log 2 + log 2 := by
      rw [← log_mul (by norm_num) (by norm_num), ← log_mul (by norm_num) (by norm_num)]
      norm_num
    have hq := Real.rpow_pos_of_pos (Q_pos b (j+1+1)) (3+β)
    have hw := w_pos b (j+1)
    rw [← Real.log_le_log_iff (by positivity) (w_pos _ _), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_mul (by norm_num) hq.ne',
      log_mul (by norm_num) hw.ne', log_mul (by norm_num) (exp_pos _).ne', log_exp,
      log_rpow (Q_pos _ _), log_Q, log_L_succ, log_L_succ, log_w, log_w,
      L_succ, ← Real.rpow_mul (L_pos _ _).le, show (5/4:ℝ)*(9/10) = 9/8 by norm_num]
    linarith only [hh, hl, he]

end GsqgSingular.Causal.Observed
