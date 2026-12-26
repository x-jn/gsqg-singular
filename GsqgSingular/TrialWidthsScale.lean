/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LayerGrowth
public import GsqgSingular.ScalesUniform

@[expose] public section

/-!
# Widths and rates in a finite row

Only the growth inequalities are used here. The rate and separation
estimates include the additional child of the last stage, whose width
is defined even when the trial has no active layer of that index.
-/

noncomputable section
open Real Set Filter
namespace GsqgSingular.TrialWidths
open LayerScale Scales

variable {α b c C first P t : ℝ} {i j n : ℕ} {g : Lengths}

theorem positive (hg : Growth b c C n g) (hf : 0 < first) (hi : i ≤ n+1)
    (ht : t ∈ Icc 0 (T b)) : 0 < width b first g i t :=
  width_pos hf (fun _ hj => hg.pos (by omega) ht)

theorem amplitude_rate (hg : Growth b c C n g) (hf : 0 < first) (hi : i ≤ n+1)
    (ht : t ∈ Icc 0 (T b)) :
    amplitude α b first g i = rate α b g i t * width b first g i t ^ α := by
  have hp : ∀ j < i, 0 < g j (T b) :=
    fun _ hj => hg.pos (by omega) (right_mem_Icc.mpr (T_pos b).le)
  have hq : ∀ j < i, 0 < g j t := fun _ hj => hg.pos (by omega) ht
  rw [← LayerScale.clock α hf hp hq, mul_assoc, ← Real.rpow_add (positive hg hf hi ht),
    neg_add_cancel, Real.rpow_zero, mul_one]

theorem rate_le (ha : 0 < α) (hu : α ≤ 2) (hg : Growth b c C n g)
    (hi : i ≤ n+1) (ht : t ∈ Icc 0 (T b)) :
    rate α b g i t ≤ 4 * H b i := by
  cases i with
  | zero => norm_num [rate]
  | succ j =>
    have hj : j ≤ n := by omega
    have h₀ := hg.pos hj ht
    have h₁ := hg.pos hj (right_mem_Icc.mpr (T_pos b).le)
    have hl : g j t / g j (T b) ≤ 2 := (div_le_iff₀ h₁).mpr
      (hg.ratio j hj t (T b) ht.1 ht.2 le_rfl)
    have h₂ : (2:ℝ) ^ α ≤ 4 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hu).trans_eq
        (by rw [Real.rpow_two]; norm_num)
    rw [rate, mul_comm (H b (j+1))]
    exact mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow (div_pos h₀ h₁).le hl ha.le).trans h₂) (H_pos _ _).le

theorem sum_rate_le (ha : 0 < α) (hu : α ≤ 2) (hb : 1 ≤ b)
    (hg : Growth b c C n g) (hi : i ≤ n+1) (ht : t ∈ Icc 0 (T b)) :
    ∑ j ∈ Finset.range (i+1), rate α b g j t ≤ 8 * H b i := by
  calc
    _ ≤ ∑ j ∈ Finset.range (i+1), 4 * H b j := by
      refine Finset.sum_le_sum fun j hj => rate_le ha hu hg ?_ ht
      exact (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hi
    _ = 4 * (∑ j ∈ Finset.range (i+1), H b j) := (Finset.mul_sum ..).symm
    _ ≤ _ := by linarith only [H_sum_le hb i]

/-- The upper bound uses no lower bound for terminal growth. -/
theorem width_succ_le (hg : Growth b c C n g) (hi : i ≤ n) (ht : t ∈ Icc 0 (T b)) :
    width b first g (i+1) t ≤ 2 * w b i := by
  have h : 1 ≤ 2 * g i t :=
    (hg.initial i hi).symm.trans_le (hg.ratio i hi 0 t le_rfl ht.1 ht.2)
  rw [width_succ, div_le_iff₀ (hg.pos hi ht), mul_comm (2:ℝ) (w b i), mul_assoc]
  exact le_mul_of_one_le_right (w_pos _ _).le h

/-- Separation on the closed lifetime, uniform in the index of truncation. -/
def Separated (b first : ℝ) (n : ℕ) (g : Lengths) : Prop :=
  ∀ i ≤ n, ∀ t ∈ Icc 0 (T b),
    width b first g (i+1) t ≤
      exp (-(9/10) * L b i ^ (9/10:ℝ)) * width b first g i t

theorem eventually_width (ha : 0 < α) (P C : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ first : ℝ, 0 < first → L b 0 ^ (-P) ≤ first ^ α →
    ∀ {c : ℝ} {n : ℕ} {g : Lengths}, Growth b c C n g → Separated b first n g := by
  have h₀ := uniform_log_cost (p := 9/10) (q := 0) (ε := α/10)
    (by norm_num) (by norm_num) (by positivity) (α * log 2) P 0 0
  have h₁ := uniform_log_cost (p := 9/10) (q := 4/5) (ε := 1/10)
    (by norm_num) (by norm_num) (by norm_num) (2 * log 2) 0 0 (1+C)
  filter_upwards [eventually_gt_atTop 0,h₀,h₁] with b hb hfirst hrest
  intro first hf hp c n g hg i hi t ht
  apply (width_succ_le hg hi ht).trans
  rw [← log_le_log_iff (mul_pos (by norm_num) (w_pos _ _))
    (mul_pos (exp_pos _) (hg.width hf hi ht)), log_mul (by norm_num) (w_pos _ _).ne',
    log_w, log_mul (exp_pos _).ne' (hg.width hf hi ht).ne', log_exp]
  cases i with
  | zero =>
    have h := log_le_log (Real.rpow_pos_of_pos (L_pos b 0) (-P)) hp
    rw [log_rpow (L_pos _ _), log_rpow hf] at h
    rw [width_zero]
    exact le_of_mul_le_mul_left (by linarith only [hfirst 0,h]) ha
  | succ i =>
    have hi' := Nat.le_of_succ_le hi
    have hg' := log_le_log (hg.pos hi' ht) (hg.upper hi' ht)
    rw [log_mul (by norm_num) (exp_pos _).ne', log_exp] at hg'
    have h := hrest (i+1)
    have eq : L b (i+1) ^ (4/5:ℝ) = L b i := by
      rw [L_succ, ← Real.rpow_mul (L_pos _ _).le]
      norm_num
    rw [eq] at h
    rw [width_succ, log_div (w_pos _ _).ne' (hg.pos hi' ht).ne', log_w]
    linarith only [h,hg',Real.rpow_le_self_of_one_le (one_lt_L hb i).le
      (by norm_num : (9/10:ℝ) ≤ 1)]

theorem Separated.le (hs : Separated b first n g) (hg : Growth b c C n g)
    (hf : 0 < first) (hi : i ≤ n+1) (hj : j ≤ i) (ht : t ∈ Icc 0 (T b)) :
    width b first g i t ≤ width b first g j t := by
  induction i, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have hk' : k ≤ n := by omega
    have he : exp (-(9/10) * L b k ^ (9/10:ℝ)) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
        (Real.rpow_nonneg (L_pos _ _).le _))
    exact (hs k hk' t ht).trans ((mul_le_of_le_one_left (hg.width hf hk' ht).le he).trans
      (ih (by omega)))

end GsqgSingular.TrialWidths
