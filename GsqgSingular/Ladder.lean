/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/Scales.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0. -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Geometric scales of the outer construction

Section 6, `ou:seq`, `ou:H`, `ou:scales` and the time windows in `ou:class`.
The parameter `b` is the initial scale L₁. Index `n` in all three sequences denotes strip
`j = n+1`, so `H b 0 = 1`. The growth and upper bounds hold with no choice of cutoffs,
Fourier modes or strip solutions.
-/

noncomputable section

open Real Filter

namespace GsqgSingular.Ladder

/-- Strip scale, with `b = L₁`. -/
def L (b : ℝ) : ℕ → ℝ
  | 0 => b
  | n + 1 => L b n ^ (5 / 4 : ℝ)

/-- Frequency scale. -/
def Q (b : ℝ) (n : ℕ) : ℝ := exp (log (L b n) ^ 2)

/-- Stretching scale. The first strip has unit stretching scale, independently of Q₁. -/
def H (b : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => Q b (n + 1) * H b n

@[simp] theorem L_zero (b : ℝ) : L b 0 = b := rfl

@[simp] theorem H_zero (b : ℝ) : H b 0 = 1 := rfl

theorem L_succ (b : ℝ) (n : ℕ) : L b (n + 1) = L b n ^ (5 / 4 : ℝ) := rfl

theorem H_succ (b : ℝ) (n : ℕ) : H b (n + 1) = Q b (n + 1) * H b n := rfl

variable {b : ℝ}

theorem L_pos (hb : 0 < b) (n : ℕ) : 0 < L b n := by
  induction n with
  | zero => exact hb
  | succ n ih => exact Real.rpow_pos_of_pos ih _

theorem initial_le_L (hb : 1 ≤ b) (n : ℕ) : b ≤ L b n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (Real.self_le_rpow_of_one_le (hb.trans ih) (by norm_num))

theorem L_le_succ (hb : 1 ≤ b) (n : ℕ) : L b n ≤ L b (n + 1) :=
  Real.self_le_rpow_of_one_le (hb.trans (initial_le_L hb n)) (by norm_num)

theorem log_L_succ (hb : 0 < b) (n : ℕ) :
    log (L b (n+1)) = (5 / 4 : ℝ) * log (L b n) :=
  Real.log_rpow (L_pos hb n) _

theorem log_L (hb : 0 < b) (n : ℕ) :
    log (L b n) = (5 / 4 : ℝ) ^ n * log b := by
  induction n with
  | zero => simp
  | succ n ih => rw [log_L_succ hb, ih, pow_succ]; ring

/-- A uniform linear lower bound convenient for summable amplitude tails. -/
theorem log_L_lower (hb : 8 ≤ log b) (hbpos : 0 < b) (n : ℕ) :
    8 + (n : ℝ) ≤ log (L b n) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [log_L_succ hbpos, Nat.cast_succ]
    linarith [Nat.cast_nonneg (α := ℝ) n]

theorem natCast_le_L (hb : 8 ≤ log b) (hbpos : 0 < b) (n : ℕ) :
    (n : ℝ) ≤ L b n := by
  linarith [log_L_lower hb hbpos n, Real.log_le_sub_one_of_pos (L_pos hbpos n)]

theorem tendsto_L (hb : 1 < b) : Tendsto (L b) atTop atTop := by
  have hbpos := zero_lt_one.trans hb
  have h : Tendsto (fun n => (5 / 4 : ℝ) ^ (n : ℕ) * log b) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 5 / 4)).atTop_mul_const
      (Real.log_pos hb)
  exact (Real.tendsto_exp_atTop.comp h).congr fun n => by
    rw [Function.comp_apply, ← log_L hbpos n, Real.exp_log (L_pos hbpos n)]

theorem one_le_Q (b : ℝ) (n : ℕ) : 1 ≤ Q b n := Real.one_le_exp (sq_nonneg _)

theorem Q_pos (b : ℝ) (n : ℕ) : 0 < Q b n := Real.exp_pos _

theorem log_Q (b : ℝ) (n : ℕ) : log (Q b n) = log (L b n) ^ 2 := Real.log_exp _

theorem one_le_H (b : ℝ) (n : ℕ) : 1 ≤ H b n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact one_le_mul_of_one_le_of_one_le (one_le_Q _ _) ih

theorem H_pos (b : ℝ) (n : ℕ) : 0 < H b n := zero_lt_one.trans_le (one_le_H b n)

theorem H_le_succ (b : ℝ) (n : ℕ) : H b n ≤ H b (n+1) :=
  le_mul_of_one_le_left (H_pos b n).le (one_le_Q _ _)

theorem Q_le_H_succ (b : ℝ) (n : ℕ) : Q b (n+1) ≤ H b (n+1) :=
  le_mul_of_one_le_right (Q_pos _ _).le (one_le_H b n)

/-- Exact finite counterpart of the geometric-series estimate leading to `ou:H`. -/
theorem log_H_identity (hb : 0 < b) (n : ℕ) :
    9 * log (H b n) + 25 * log b ^ 2 = 25 * log (Q b n) := by
  induction n with
  | zero => simp [log_Q]
  | succ n ih =>
    rw [H_succ, Real.log_mul (Q_pos _ _).ne' (H_pos _ _).ne', log_Q, log_L_succ hb]
    rw [log_Q] at ih
    linarith

theorem H_bound (hb : 0 < b) (n : ℕ) : H b n ≤ Q b n ^ (25 / 9 : ℝ) := by
  rw [← Real.log_le_log_iff (H_pos _ _) (Real.rpow_pos_of_pos (Q_pos _ _) _),
    Real.log_rpow (Q_pos _ _)]
  linarith [log_H_identity hb n, sq_nonneg (log b)]

theorem Hp_bound (hb : 0 < b) (n : ℕ) : H b n ≤ Q b (n + 1) ^ (16 / 9 : ℝ) := by
  rw [← Real.log_le_log_iff (H_pos _ _) (Real.rpow_pos_of_pos (Q_pos _ _) _),
    Real.log_rpow (Q_pos _ _), log_Q, log_L_succ hb]
  have h := log_H_identity hb n
  rw [log_Q] at h
  linarith [sq_nonneg (log b)]

/-- All five bounds in `ou:H`. -/
theorem outer_bounds (hb : 1 ≤ b) (n : ℕ) :
    Q b (n+1) ≤ H b (n+1) ∧ H b (n+1) ≤ Q b (n+1) ^ (25 / 9 : ℝ) ∧
    1 ≤ H b n ∧ H b n ≤ Q b (n+1) ^ (16 / 9 : ℝ) ∧ b ^ 40 ≤ L b n ^ 40 :=
  ⟨Q_le_H_succ b n, H_bound (zero_lt_one.trans_le hb) _, one_le_H b n,
    Hp_bound (zero_lt_one.trans_le hb) n,
    pow_le_pow_left₀ (zero_le_one.trans hb) (initial_le_L hb n) _⟩

/-- Numerical hypotheses sent from §6 to §5 by `co:hyp`. -/
theorem interface_bounds (hb : 1 ≤ b) (n : ℕ) :
    1 ≤ H b n ∧ H b n ≤ H b (n+1) ∧ H b (n+1) ≤ Q b (n+1) ^ 3 ∧
    b ^ 40 ≤ L b (n+1) ^ 40 := by
  refine ⟨one_le_H _ _, H_le_succ _ _, (H_bound (zero_lt_one.trans_le hb) _).trans ?_,
    (outer_bounds hb (n+1)).2.2.2.2⟩
  convert Real.rpow_le_rpow_of_exponent_le (one_le_Q b (n+1)) (by norm_num : (25 / 9 : ℝ) ≤ 3) using 1
  norm_num

/-- Q diverges when the initial scale exceeds one. -/
theorem tendsto_Q (hb : 1 < b) : Tendsto (Q b) atTop atTop := by
  have h := Real.tendsto_log_atTop.comp (tendsto_L hb)
  exact Real.tendsto_exp_atTop.comp (h.atTop_mul_atTop₀ h) |>.congr fun _ => by
    simp only [Q, Function.comp_apply, pow_two]

/-- The divergence used in `ou:big` to contradict a uniform C² bound. -/
theorem tendsto_H (hb : 1 < b) : Tendsto (H b) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_Q hb)
  filter_upwards [eventually_ge_atTop 1] with n hn
  cases n with
  | zero => exact absurd hn (Nat.not_succ_le_zero 0)
  | succ n => exact Q_le_H_succ b n

/-! ## Nested time windows -/

/-- The estimate for nesting consecutive intervals Iⱼ in `ou:class`. -/
theorem pow40_step (hb : 8 ≤ log b) (hbpos : 0 < b) (n : ℕ) :
    L b (n+1) ^ 40 ≤ Q b (n+1) * L b n ^ 40 := by
  have hp : 0 < L b n ^ 40 := pow_pos (L_pos hbpos n) _
  have hlarge : 8 ≤ log (L b n) := by
    linarith [log_L_lower hb hbpos n, Nat.cast_nonneg (α := ℝ) n]
  rw [← Real.log_le_log_iff (pow_pos (L_pos hbpos _) _) (mul_pos (Q_pos _ _) hp),
      Real.log_mul (Q_pos _ _).ne' hp.ne', log_Q, log_pow, log_pow, log_L_succ hbpos]
  norm_num
  nlinarith [mul_nonneg (sub_nonneg.mpr hlarge) (show 0 ≤ log (L b n) by linarith)]

/-- Time scale Lⱼ⁴⁰/Hⱼ can only decrease as the strip gets thinner. -/
theorem timeScale_antitone (hb : 8 ≤ log b) (hbpos : 0 < b) :
    Antitone (fun n => L b n ^ 40 / H b n) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [div_le_div_iff₀ (H_pos _ _) (H_pos _ _), H_succ]
  calc
    _ ≤ (Q b (n+1) * L b n ^ 40) * H b n :=
      mul_le_mul_of_nonneg_right (pow40_step hb hbpos n) (H_pos _ _).le
    _ = _ := by ring

theorem timeScale_le_initial (hb : 8 ≤ log b) (hbpos : 0 < b) (n : ℕ) :
    L b n ^ 40 / H b n ≤ b ^ 40 := by
  simpa using timeScale_antitone hb hbpos (Nat.zero_le n)

/-- Last condition on the time variables in the proof of `co:hyp`. -/
theorem window_le_final (hb : 8 ≤ log b) (hbpos : 0 < b)
    {τ : ℝ} (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) (n : ℕ) :
    τ * L b n ^ 40 / H b n ≤ τ * b ^ 40 ∧ τ * b ^ 40 ≤ b ^ 40 := by
  rw [mul_div_assoc]
  exact ⟨mul_le_mul_of_nonneg_left (timeScale_le_initial hb hbpos n) hτ,
    mul_le_of_le_one_left (pow_nonneg hbpos.le _) hτ'⟩

/-- Maximal time windows in the inductive hypothesis M2. -/
def window (b τ : ℝ) (n : ℕ) : Set ℝ :=
  Set.Icc (b ^ 40 - τ * L b n ^ 40 / H b n) (b ^ 40)

theorem window_zero (b τ : ℝ) : window b τ 0 = Set.Icc ((1-τ) * b^40) (b^40) := by
  simp [window, sub_mul]

theorem window_antitone (hb : 8 ≤ log b) (hbpos : 0 < b) {τ : ℝ} (hτ : 0 ≤ τ) :
    Antitone (window b τ) := by
  intro m n hmn
  apply Set.Icc_subset_Icc _ le_rfl
  apply sub_le_sub_left
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (timeScale_antitone hb hbpos hmn) hτ

/-! ## Uniform comparisons -/

private theorem power_vs_log_square {N η : ℝ} (hη : 0 < η) {x : ℝ} (hx : 1 ≤ x)
    (hlarge : N / η ≤ log x) :
    x ^ N ≤ exp (log x ^ 2) ^ η := by
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hxpos _)
      (Real.rpow_pos_of_pos (exp_pos _) _), log_rpow hxpos, log_rpow (exp_pos _), log_exp]
  calc
    N * log x ≤ η * log x * log x :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀' hη).mp hlarge) (Real.log_nonneg hx)
    _ = _ := by ring

/-- In the parameters of `ou:scales`, the logarithm of Q is smaller than any
positive power of the preceding scale. The exponent r can be chosen after N and η. -/
theorem Q_subpower {N η r : ℝ} (hη : 0 < η) (hr : 0 < r) :
    ∀ᶠ x : ℝ in atTop,
      exp (log (x ^ (5 / 4 : ℝ)) ^ 2) ^ N ≤ exp (η * x ^ r) := by
  have h := ((isLittleO_log_rpow_rpow_atTop 2 hr).const_mul_left (N * (5 / 4 : ℝ)^2)).def hη
  filter_upwards [eventually_gt_atTop 0, h] with x hx h
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos (exp_pos _) _) (exp_pos _),
    log_rpow (exp_pos _), log_exp, log_exp, log_rpow hx]
  rw [show (2 : ℝ) = (↑(2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos hx r).le] at h
  calc
    _ = (N * (5 / 4 : ℝ)^2) * log x ^ 2 := by ring
    _ ≤ _ := (Real.le_norm_self _).trans h

/-- All four comparisons of `ou:scales` simultaneously. The threshold is independent
of n. Here C is the positive exponent C_M in M_a = Q^C. -/
theorem comparison {N η C : ℝ} (hη : 0 < η) (hC : 0 < C) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ b : ℝ, B ≤ b → ∀ n : ℕ,
      L b (n+1) ^ N ≤ Q b (n+1) ^ η ∧
      Q b (n+1) ^ N ≤ exp (η * L b n ^ (1 / 10 : ℝ)) ∧
      N * L b n ≤ η * L b (n+1) ∧
      N * L b (n+1) ^ N ≤ η * Q b (n+1) ^ C := by
  have event : ∀ᶠ x : ℝ in atTop,
      1 ≤ x ∧ N / η ≤ x ∧ N / η ≤ Real.log x ∧ (N + 1) / C ≤ Real.log x ∧
      N / η ≤ x ^ (1 / 4 : ℝ) ∧
      exp (log (x ^ (5 / 4 : ℝ)) ^ 2) ^ N ≤ exp (η * x ^ (1 / 10 : ℝ)) := by
    exact (eventually_ge_atTop 1).and <| (eventually_ge_atTop _).and <|
      (Real.tendsto_log_atTop.eventually_ge_atTop _).and <|
      (Real.tendsto_log_atTop.eventually_ge_atTop _).and <|
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually_ge_atTop _).and
        (Q_subpower hη (by norm_num))
  obtain ⟨B, hB⟩ := eventually_atTop.mp event
  have hB1 := (hB B le_rfl).1
  refine ⟨B, hB1, ?_⟩
  intro b hb n
  have hb1 := hB1.trans hb
  obtain ⟨_, _, _, _, hsmall, hsub⟩ := hB _ (hb.trans (initial_le_L hb1 n))
  obtain ⟨hL, hNη, hNlog, hCLog, _⟩ := hB _ (hb.trans (initial_le_L hb1 (n+1)))
  have hpos := L_pos (zero_lt_one.trans_le hb1) n
  have hpos' := L_pos (zero_lt_one.trans_le hb1) (n+1)
  refine ⟨power_vs_log_square hη hL hNlog, hsub, ?_, ?_⟩
  · rw [L_succ, show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.rpow_add_one hpos.ne',
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀' hη).mp hsmall) hpos.le
  · calc
      _ ≤ η * L b (n+1) * L b (n+1) ^ N :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀' hη).mp hNη)
          (Real.rpow_pos_of_pos hpos' N).le
      _ = η * L b (n+1) ^ (N + 1) := by rw [Real.rpow_add_one hpos'.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (power_vs_log_square hC hL hCLog) hη.le


/-! ## Uniform product and prefix-sum estimates -/

theorem L_double (hb : 8 ≤ log b) (hbpos : 0 < b) (n : ℕ) :
    2 * L b n ≤ L b (n+1) := by
  rw [← log_le_log_iff (mul_pos two_pos (L_pos hbpos n)) (L_pos hbpos _),
    Real.log_mul two_pos.ne' (L_pos hbpos _).ne', log_L_succ hbpos]
  linarith [log_L_lower hb hbpos n, Nat.cast_nonneg (α := ℝ) n,
    Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem Q_ge_two (hb : 8 ≤ log b) (hbpos : 0 < b) (n : ℕ) : 2 ≤ Q b n := by
  have hlarge : 8 ≤ log (L b n) := by
    linarith [log_L_lower hb hbpos n, Nat.cast_nonneg (α := ℝ) n]
  unfold Q
  apply le_trans _ (Real.add_one_le_exp _)
  nlinarith

theorem H_double (hb : 8 ≤ log b) (hbpos : 0 < b) (n : ℕ) :
    2 * H b n ≤ H b (n+1) :=
  mul_le_mul_of_nonneg_right (Q_ge_two hb hbpos _) (H_pos _ _).le

/-- The small per-strip loss in the M1 estimate. -/
def loss (b : ℝ) (n : ℕ) := 1 / L b n ^ 10

/-- Product pⱼ used in `ou:class`. -/
def p (b : ℝ) (n : ℕ) := ∏ i ∈ Finset.range (n+1), (1 + loss b i)

theorem p_succ (b : ℝ) (n : ℕ) : p b (n+1) = p b n * (1 + loss b (n+1)) :=
  Finset.prod_range_succ _ _

theorem loss_pos (hbpos : 0 < b) (n : ℕ) : 0 < loss b n :=
  one_div_pos.mpr (pow_pos (L_pos hbpos n) _)

theorem loss_step (hb : 8 ≤ log b) (hbpos : 0 < b) (n : ℕ) :
    2 * loss b (n+1) ≤ loss b n := by
  unfold loss
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (pow_pos (L_pos hbpos _) _)
    (pow_pos (L_pos hbpos _) _), one_mul]
  calc
    _ ≤ 2 ^ 10 * L b n ^ 10 :=
      mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (L_pos hbpos _).le _)
    _ ≤ _ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg two_pos.le (L_pos hbpos _).le)
        (L_double hb hbpos n) _

/-- Quantitative slack 2·lossⱼ is preserved despite the product of the losses. -/
theorem p_bound_slack (hb : 8 ≤ log b) (hbpos : 0 < b) (n : ℕ) :
    p b n ≤ 2 * (1 - loss b n) := by
  induction n with
  | zero =>
    have hb3 : 3 ≤ b := by linarith [Real.log_le_sub_one_of_pos hbpos]
    have hb10 : 3 ≤ b ^ 10 := by
      exact hb3.trans (by
        simpa using pow_le_pow_right₀ (show 1 ≤ b by linarith) (by norm_num : 1 ≤ (10 : ℕ)))
    have hloss : loss b 0 ≤ 1 / 3 := by
      unfold loss
      rw [L_zero, div_le_div_iff₀ (pow_pos hbpos _) (by norm_num)]
      simpa
    rw [p, Nat.zero_add, Finset.range_one, Finset.prod_singleton]
    linarith
  | succ n ih =>
    rw [p_succ]
    have h := loss_pos hbpos (n+1)
    apply le_trans (mul_le_mul_of_nonneg_right ih (by positivity))
    nlinarith [loss_step hb hbpos n, mul_pos (loss_pos hbpos n) h]

theorem p_bound (hb : 8 ≤ log b) (hbpos : 0 < b) (n : ℕ) : p b n ≤ 2 := by
  linarith [p_bound_slack hb hbpos n, loss_pos hbpos n]

/-- Prefix sums for `ou:old` (k = 1) and Step 4 of `ou:end` (k = 2). -/
theorem sum_H_pow (hb : 8 ≤ log b) (hbpos : 0 < b) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), H b i ^ k ≤ 2 * H b n ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : (2 : ℝ) ≤ 2 ^ k := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
    have hstep : 2 * H b n ^ k ≤ H b (n+1) ^ k := by
      calc
        _ ≤ 2 ^ k * H b n ^ k :=
          mul_le_mul_of_nonneg_right h2 (pow_nonneg (H_pos _ _).le _)
        _ ≤ _ := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (mul_nonneg two_pos.le (H_pos _ _).le) (H_double hb hbpos n) _
    rw [Finset.sum_range_succ]
    linarith

/-- The final contradiction in `ou:main`. Any quantity with the M3 lower bound
is unbounded, however small the fixed positive constant may be. -/
theorem no_uniform_bound (hb : 1 < b) {c : ℝ} (hc : 0 < c)
    {M : ℕ → ℝ} (hlower : ∀ n, c * H b n ≤ M n) :
    ¬ ∃ C : ℝ, ∀ n, M n ≤ C := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := ((tendsto_H hb).const_mul_atTop hc |>.eventually_gt_atTop C).exists
  exact hn.not_ge ((hlower n).trans (hC n))


/-! ## Inputs of the central comparison -/

/-- Every eventual lower-scale estimate holds simultaneously at all indices
once the first scale is chosen. -/
theorem all_strips {P : ℝ → Prop} (h : ∀ᶠ x in atTop, P x) :
    ∀ᶠ b : ℝ in atTop, ∀ n : ℕ, P (L b n) := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop A] with b hb hbA n
  exact hA _ (hbA.trans (initial_le_L hb n))

/-- D in `ou:par2`, using the preceding scale for j ≥ 2. -/
def D (α b : ℝ) (n : ℕ) : ℝ := exp (α / 100 * √(L b n))

/-- Every fixed real power of Q is eventually dominated by every positive power
of D, uniformly across strips. In particular D^α pays for Q^(10 + C_M). -/
theorem Q_le_D {α p : ℝ} (hα : 0 < α) (hp : 0 < p) (N : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ n : ℕ, Q b (n+1) ^ N ≤ D α b n ^ p := by
  have he := all_strips (Q_subpower (N := N)
    (show 0 < α / 100 * p by positivity) (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [he] with b h n
  rw [D, ← exp_mul, sqrt_eq_rpow, mul_right_comm (α / 100)]
  exact h n

end GsqgSingular.Ladder
