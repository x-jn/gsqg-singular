/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.TrialWidthsScale
public import GsqgSingular.TrialVelocity

@[expose] public section

/-!
# Actual trial amplitudes and the young field

The tail at i excludes layer i and includes i+1 if it is active.
In particular, no agreement condition is used for any inactive amplitude.
-/

noncomputable section
open Real Set Filter
namespace GsqgSingular.TrialWidths
open LayerScale Scales TrialYoung
open TrialUpdate (Trials)

variable {α b c C c' C' first d B : ℝ} {i n : ℕ} {g : Lengths}
  {W : ℕ → Schauder.Window} {z : Trials W α b first c C}

/-- Convert the first amplitude floor into the width floor used in
the estimates for the observed matrix, with no loss in its exponent. -/
theorem first_floor {P : ℝ} (ha : 0 < α) (hf : 0 < first)
    (hp : L b 0 ^ (-P) ≤ first ^ α) : L b 0 ^ (-(P/α)) ≤ first := by
  apply (Real.rpow_le_rpow_iff (Real.rpow_nonneg (L_pos b 0).le _) hf.le ha).mp
  rw [← Real.rpow_mul (L_pos b 0).le, neg_mul, div_mul_cancel₀ _ ha.ne']
  exact hp

theorem mass_succ (hi : i < n) (z : Trials W α b first c C) :
    mass n i z = Schauder.amplitude z (i+1) + mass n (i+1) z := by
  unfold mass tail
  rw [show n-i = n-(i+1)+1 by omega, Finset.sum_range_succ', Nat.add_zero, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [show i+(j+1)+1 = i+1+j+1 by omega]

def TailBound (n : ℕ) (z : Trials W α b first c C) : Prop :=
  ∀ i < n, mass n i z ≤ 2 * Schauder.amplitude z (i+1)

theorem eventually_tail (ha : 0 < α) (hc : 0 < c) (C P : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ first : ℝ, L b 0 ^ (-P) ≤ first ^ α →
    ∀ (W : ℕ → Schauder.Window) (z : Trials W α b first c C) (n : ℕ), TailBound n z := by
  filter_upwards [uniform_mass ha hc (by positivity : 0 < α*c/2) C P] with b hb
  intro first hp W z n i hi
  rw [mass_succ hi]
  have h := (hb first hp W z n (i+1)).2
  simp only [neg_zero, zero_mul, exp_zero, one_mul] at h
  linarith only [h]

variable (ha : 1 < α) (hu : α ≤ 2)

/-- Empty here means zero as an entire path, even away from the time interval. -/
theorem younger_last (B : ℝ) (n : ℕ) (z : Trials W α b first c C) :
    younger ha hu B n z n = 0 := by
  funext t x
  simp [younger,tail]

theorem younger_le (hf : 0 < first) (hm : TailBound n z)
    (he : ∀ j ≤ n, Schauder.amplitude z j = amplitude α b first g j)
    (hi : i < n) (t : Icc 0 (T b)) (x : Point) :
    younger ha hu B n z i t x ∈ Icc 0 (2 * amplitude α b first g (i+1)) := by
  obtain ⟨h₁,h₂⟩ := younger_range ha hu hf B n z i t x
  rw [← he _ hi]
  exact ⟨h₁,h₂.trans (hm i hi)⟩

theorem eventually_younger (hc : 0 < c) (C P : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ first : ℝ, 0 < first → L b 0 ^ (-P) ≤ first ^ α →
    ∀ (W : ℕ → Schauder.Window) (z : Trials W α b first c C) (B : ℝ) (n : ℕ) (g : Lengths),
      (∀ j ≤ n, Schauder.amplitude z j = amplitude α b first g j) →
    ∀ i < n, ∀ (t : Icc 0 (T b)) (x : Point),
      younger ha hu B n z i t x ∈ Icc 0 (2 * amplitude α b first g (i+1)) := by
  filter_upwards [eventually_tail (zero_lt_one.trans ha) hc C P] with b h
  intro first hf hp W z B n g he i hi
  exact younger_le ha hu hf (h first hp W z n) he hi

theorem younger_bound (hf : 0 < first) (hg : Growth b c' C' n g)
    (hm : TailBound n z)
    (he : ∀ j ≤ n, Schauder.amplitude z j = amplitude α b first g j)
    (hi : i ≤ n) (t : Icc 0 (T b)) (x : Point) :
    |younger ha hu B n z i t x| ≤ 8 * H b (i+1) * width b first g (i+1) t ^ α := by
  have hp := positive hg hf (Nat.succ_le_succ hi) t.property
  rcases hi.eq_or_lt with rfl|hi'
  · rw [younger_last]
    simp only [Pi.zero_apply, abs_zero]
    exact mul_nonneg (mul_pos (by norm_num) (H_pos _ _)).le (Real.rpow_pos_of_pos hp _).le
  obtain ⟨h₁,h₂⟩ := younger_le (B := B) ha hu hf hm he hi' t x
  rw [abs_of_nonneg h₁]
  refine h₂.trans ?_
  rw [amplitude_rate hg hf (Nat.succ_le_succ hi) t.property, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (by linarith only [rate_le (zero_lt_one.trans ha) hu hg (Nat.succ_le_succ hi) t.property])
    (Real.rpow_pos_of_pos hp _).le

/-- Uniform exponential smallness of the unrestricted source after rescaling
in *every* existing strip, including the first. No spatial cutoff is used. -/
theorem eventually_normalized (hc : 0 < c) (hd : d < α*c/2) (C P : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ first : ℝ, 0 < first → L b 0 ^ (-P) ≤ first ^ α →
    ∀ (W : ℕ → Schauder.Window) (z : Trials W α b first c C) (B : ℝ) (n : ℕ) (g : Lengths),
    ∀ {c' C' : ℝ}, Growth b c' C' n g →
      (∀ j ≤ n, Schauder.amplitude z j = amplitude α b first g j) →
    ∀ i ≤ n, ∀ (t : Icc 0 (T b)) (x : Point),
      width b first g i t ^ (-α) * |younger ha hu B n z i t x| ≤ exp (-d * L b i) := by
  obtain ⟨r,hr,hr'⟩ := exists_between hd
  have ha' := zero_lt_one.trans ha
  filter_upwards [uniform_mass ha' hc hr' C P, uniform_log_cost (p := 1) (q := 0)
    (by norm_num) (by norm_num) (sub_pos.mpr hr) (log 4) 0 3 0] with b hm hlog
  intro first hf hp W z B n g c' C' hg he i hi t x
  obtain ⟨h₁,h₂⟩ := younger_range ha hu hf B n z i t x
  have hh := h₂.trans (hm first hp W z n i).2
  have hw := hg.width hf hi t.property
  have hi' : i ≤ n+1 := by omega
  rw [he i hi, amplitude_rate hg hf hi' t.property] at hh
  rw [abs_of_nonneg h₁]
  calc
    _ ≤ width b first g i t ^ (-α) *
        (exp (-r * L b i) * (rate α b g i t * width b first g i t ^ α)) :=
      mul_le_mul_of_nonneg_left hh (Real.rpow_pos_of_pos hw _).le
    _ = exp (-r * L b i) * rate α b g i t := by
      rw [← mul_assoc (exp _), mul_comm (width b first g i t ^ (-α)), mul_assoc,
        ← Real.rpow_add hw, add_neg_cancel, Real.rpow_zero, mul_one]
    _ ≤ exp (-r * L b i) * (4 * Q b i ^ 3) := mul_le_mul_of_nonneg_left
      ((rate_le ha' hu hg hi' t.property).trans
        (mul_le_mul_of_nonneg_left (H_le_Q_cube b i) (by norm_num))) (exp_pos _).le
    _ ≤ _ := by
      have hQ := Q_pos b i
      have h := hlog i
      simp only [zero_mul,add_zero,Real.rpow_one] at h
      rw [← log_le_log_iff (by positivity) (exp_pos _),
        log_mul (exp_pos _).ne' (by positivity), log_mul (by norm_num) (pow_pos hQ _).ne',
        log_exp, log_exp, log_pow, log_Q]
      push_cast
      linarith only [h]

end GsqgSingular.TrialWidths
