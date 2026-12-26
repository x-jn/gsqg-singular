/- Jianuo Xu, 2026. CC BY 4.0. Adapted from x-jn/gsqg-blowup,
   Gsqg/StripTimes.lean, commit 5315524442723829cee65b04dccfa85617ac1f0a. -/
module

public import GsqgSingular.Ladder
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Quantitative thresholds for the time change

The uniform comparisons used in §5.1 and Lemma 5.2. The order of quantifiers
matters here. We fix α, the constants of (H2), the two bounds on λ_f and
the length fraction τ. All subsequent cutoffs are independent of H, H_p,
T, the exterior data, and the strip index.
-/

noncomputable section
namespace GsqgSingular.StripTimes

open Filter Real Set

def nextScale (l : ℝ) := l ^ (5 / 4 : ℝ)

def q (l : ℝ) := exp (log (nextScale l) ^ 2)

def exponent (α : ℝ) := 2010 / α

def epsilon (l : ℝ) := exp (-(nextScale l ^ (1 / 15 : ℝ)))

theorem q_pos (l : ℝ) : 0 < q l := exp_pos _

theorem q_ge_one (l : ℝ) : 1 ≤ q l := Real.one_le_exp (sq_nonneg _)

theorem log_q {l : ℝ} (hl : 0 < l) : log (q l) = (5 / 4 * log l) ^ 2 := by
  rw [q, log_exp, nextScale, log_rpow hl]

theorem exponent_mul {α : ℝ} (hα : 0 < α) : exponent α * (α / 2) = 1005 := by
  rw [exponent, ← mul_div_assoc, div_mul_cancel₀ _ hα.ne']
  norm_num

/-- The margin is positive for each fixed α below two and vanishes
as α tends to two. The cutoff in `eventual_requirements` may depend on it. -/
theorem exponent_strict {α : ℝ} (hα : 0 < α) (hα' : α < 2) :
    1005 < exponent α := by
  rw [exponent, lt_div_iff₀ hα]
  linarith

theorem exponent_large {α : ℝ} (hα : 0 < α) (hα' : α < 2) :
    1005 ≤ exponent α := (exponent_strict hα hα').le

/-- A later threshold in frequency gives at least the same early saving. -/
theorem exponent_threshold {α A : ℝ} (ha : 0 < α) (hA : exponent α ≤ A) :
    1005 ≤ A * (α / 2) :=
  (exponent_mul ha).symm.trans_le (mul_le_mul_of_nonneg_right hA (by positivity))

/-- For α below two, increasing the fixed exponent of Q also increases
the spare power available for the coefficient estimates. -/
theorem exponent_slack {α A : ℝ} (ha : 0 < α) (ha' : α < 2) (hA : exponent α ≤ A) :
    exponent α - 1005 ≤ A - A * (α / 2) := by
  rw [← exponent_mul ha, ← mul_one_sub, ← mul_one_sub]
  exact mul_le_mul_of_nonneg_right hA (by linarith)

theorem epsilon_eq {l : ℝ} (hl : 0 < l) :
    epsilon l = exp (-(l ^ (1 / 12 : ℝ))) := by
  rw [epsilon, nextScale, ← Real.rpow_mul hl.le]
  norm_num

/-- Any fixed multiple of a power of ℓ is eventually below Q^η. -/
theorem power_absorbed (C r : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ l : ℝ in atTop, C * l ^ r ≤ q l ^ η := by
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop 1,
    tendsto_log_atTop.eventually_ge_atTop ((r+1) / (η * (5/4)^2))] with l hl hl' h
  have hpos := zero_lt_one.trans_le hl'
  calc
    C * l ^ r ≤ l ^ (r + 1) := by
      rw [Real.rpow_add_one hpos.ne', mul_comm C]
      exact mul_le_mul_of_nonneg_left hl (Real.rpow_pos_of_pos hpos _).le
    _ ≤ q l ^ η := by
      rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hpos _)
        (Real.rpow_pos_of_pos (q_pos _) _), log_rpow hpos, log_rpow (q_pos _), log_q hpos]
      have hb := (div_le_iff₀ (by positivity)).mp h
      convert mul_le_mul_of_nonneg_right hb (Real.log_nonneg hl') using 1
      ring

/-- A logarithmic loss from Q and any lower power of ℓ can be absorbed
simultaneously in the exponent of a stretched exponential. -/
theorem log_losses (u v w : ℝ) {a b η : ℝ}
    (hb : 0 < b) (hab : a < b) (hη : 0 < η) :
    ∀ᶠ l : ℝ in atTop, u + v * log (q l) + w * l ^ a ≤ η * l ^ b := by
  have hthird : 0 < η / 3 := by positivity
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_rpow_atTop hb).eventually_ge_atTop (u / (η / 3)),
    GsqgSingular.Ladder.Q_subpower (N := v) hthird hb,
    (tendsto_rpow_atTop (sub_pos.mpr hab)).eventually_ge_atTop (w / (η / 3))]
    with l hl hu hv hw
  have hu' := (div_le_iff₀' hthird).mp hu
  have hv' : v * log (q l) ≤ η / 3 * l ^ b := by
    change q l ^ v ≤ exp (η / 3 * l ^ b) at hv
    rw [Real.rpow_def_of_pos (q_pos _), Real.exp_le_exp, mul_comm] at hv
    exact hv
  have hw' : w * l ^ a ≤ η / 3 * l ^ b := by
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀' hthird).mp hw)
      (Real.rpow_pos_of_pos hl a).le
    rw [mul_assoc, ← Real.rpow_add hl, sub_add_cancel] at h
    exact h
  linarith

/-- All three small terms in (5.1) receive the same exponential budget.
The additive log 3 reserves room for summing over the three terms. -/
private theorem third_bound {l C x : ℝ} (hl : 0 < l) (hx : 0 < x)
    (h : log 3 + C * log (q l) + log x + 2 * l ^ (1/12 : ℝ) ≤ 0) :
    q l ^ C * x ≤ epsilon l ^ 2 / 3 := by
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3), epsilon_eq hl,
    ← Real.log_le_log_iff (by have := q_pos l; positivity) (by positivity),
    Real.log_mul (by have := q_pos l; positivity) (by norm_num),
    Real.log_mul (Real.rpow_pos_of_pos (q_pos _) _).ne' hx.ne',
    Real.log_rpow (q_pos _), Real.log_pow, Real.log_exp]
  norm_num
  linarith

/-- All four comparisons of `st:eps`. Here D is the comparison width
and d the kernel cutoff. The proof does not use the sequence of strips. -/
theorem strip_comparisons {α c₀ : ℝ} (ha : 0 < α) (hc₀ : 0 < c₀) (C M : ℝ) :
    ∀ᶠ l : ℝ in atTop,
      let L := nextScale l
      let Q := q l
      let D := exp (α / 100 * √l)
      let d := D / (100 * Q ^ M)
      L ^ C ≤ Q ^ (1 / 100 : ℝ) ∧
      Q ^ C * (D ^ (-α/4) + d ^ (-α) + exp (-(l ^ (1/10 : ℝ)))) ≤ epsilon l ^ 2 ∧
      epsilon l ≤ Q ^ (-C) ∧
      Q ^ C * exp (C * l) ≤ exp (c₀ * L / 100) := by
  have h₁ := power_absorbed 1 (5/4 * C) (by norm_num : (0 : ℝ) < 1 / 100)
  have hD := log_losses (log 3) C 2 (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (1:ℝ)/12 < 1/2) (by positivity : 0 < α^2 / 400)
  have hd := log_losses (log 3 + α * log 100) (C + α * M) 2 (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (1:ℝ)/12 < 1/2) (by positivity : 0 < α^2 / 100)
  have he := log_losses (log 3) C 2 (by norm_num : (0:ℝ) < 1/10)
    (by norm_num : (1:ℝ)/12 < 1/10) (by norm_num : (0:ℝ) < 1)
  have h₂ := log_losses 0 C 0 (by norm_num : (0:ℝ) < 1/12)
    (by norm_num : (0:ℝ) < 1/12) (by norm_num : (0:ℝ) < 1)
  have h₃ := log_losses 0 C C (by norm_num : (0:ℝ) < 5/4)
    (by norm_num : (1:ℝ) < 5/4) (by positivity : 0 < c₀/100)
  filter_upwards [eventually_gt_atTop 0, h₁, hD, hd, he, h₂, h₃]
    with l hl h₁ hD hd he h₂ h₃
  have hq := q_pos l
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [nextScale, one_mul, Real.rpow_mul hl.le] using h₁
  · let D := exp (α / 100 * √l)
    let d := D / (100 * q l ^ M)
    have hDp : 0 < D := Real.exp_pos _
    have hdp : 0 < d := by unfold d; positivity
    have a : q l ^ C * D ^ (-α/4) ≤ epsilon l ^ 2 / 3 := by
      apply third_bound hl (by positivity)
      rw [log_rpow hDp, show log D = _ from Real.log_exp _, Real.sqrt_eq_rpow]
      linarith
    have b : q l ^ C * d ^ (-α) ≤ epsilon l ^ 2 / 3 := by
      apply third_bound hl (by positivity)
      rw [log_rpow hdp, show log d = _ from Real.log_div hDp.ne'
        (by positivity : 100 * q l ^ M ≠ 0), Real.log_mul (by norm_num)
        (Real.rpow_pos_of_pos hq _).ne', log_rpow hq, show log D = _ from Real.log_exp _,
        Real.sqrt_eq_rpow]
      linarith
    have e : q l ^ C * exp (-(l ^ (1/10 : ℝ))) ≤ epsilon l ^ 2 / 3 := by
      apply third_bound hl (by positivity)
      rw [log_exp]
      linarith
    change q l ^ C * (D ^ (-α/4) + d ^ (-α) + _) ≤ _
    rw [mul_add, mul_add]
    linarith
  · rw [epsilon_eq hl, Real.rpow_def_of_pos hq, Real.exp_le_exp]
    linarith
  · rw [Real.rpow_def_of_pos hq, ← Real.exp_add, Real.exp_le_exp, nextScale]
    rw [Real.rpow_one] at h₃
    linarith

/-- Numerical inputs for the change of time. Here c,C are the constants
in (H2), lo,hi are the frequency bounds, P = H_p, and K is any prescribed
positive constant. All frequencies and lengths within the indicated
bounds can be used at the same lower cutoff. -/
structure Requirements (α c C lo hi τ K l L Q : ℝ) (A : ℝ := exponent α) : Prop where
  threshold : exponent α ≤ A
  l_ge : 1 ≤ l
  L_ge : 1 ≤ L
  Q_ge : 4 ≤ Q
  inv_lo : lo⁻¹ ≤ Q
  C_le : 4 * C ≤ Q
  reserve : 4 * C ≤ Q ^ (exponent α - 1005)
  T_le : L ^ 40 ≤ Q
  small_freq : ∀ f ∈ Icc lo hi, f * l ^ 2 ≤ Q
  above : ∀ f ∈ Icc lo hi, 2 * f < Q ^ A
  crosses : ∀ f ∈ Icc lo hi, log (Q ^ A / f) < 2 * c * τ * l
  width : ∀ f ∈ Icc lo hi, log (Q ^ A / f) ≤ 2 * c * (l ^ 39)⁻¹ * √Q
  late : ∀ S : ℝ, S ≤ K * L ^ 41 → K * (S + 1) ≤ √Q
  close : ∀ P : ℝ, 1 ≤ P → 2 * exp (-(l ^ (1 / 10 : ℝ))) ≤ c * P / 2
  slow : C / c^2 * (l ^ 39)⁻¹ ≤ α / 4
  lower : 4 * l ^ 39 ≤ α * c^2 * Q
  error : 2 * exp (-(l ^ (1 / 10 : ℝ))) * Q ^ A ≤ epsilon l ^ 2

theorem tendsto_q : Tendsto q atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  simpa only [Real.rpow_zero, mul_one, Real.rpow_one] using
    power_absorbed b 0 (by norm_num : (0:ℝ) < 1)

private theorem eventual_join_bounds {A c lo τ : ℝ} (hc : 0 < c)
    (hlo : 0 < lo) (hτ : 0 < τ) :
    ∀ᶠ l : ℝ in atTop, ∀ f : ℝ, lo ≤ f →
      log (q l ^ A / f) < 2 * c * τ * l ∧
      log (q l ^ A / f) ≤ 2 * c * (l ^ 39)⁻¹ * √(q l) := by
  have hlog := log_losses (-log lo) A 0 (by norm_num : (0:ℝ) < 1)
    (by norm_num : (0:ℝ) < 1) (by positivity : 0 < c * τ)
  have hlog' := log_losses (-log lo) A 0 (by norm_num : (0:ℝ) < 1)
    (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < 1)
  have hpow := power_absorbed (1 / (2 * c)) 40 (by norm_num : (0:ℝ) < 1 / 2)
  filter_upwards [eventually_gt_atTop 0, hlog, hlog', hpow] with l hl hlog hlog' hpow
  intro f hf
  rw [Real.log_div (Real.rpow_pos_of_pos (q_pos l) _).ne' (hlo.trans_le hf).ne',
    Real.log_rpow (q_pos l)]
  have hle := Real.log_le_log hlo hf
  rw [Real.rpow_one] at hlog hlog'
  have hcp : 0 < c * τ * l := by positivity
  refine ⟨by linarith, le_trans (show A * log (q l) - log f ≤ l by linarith) ?_⟩
  rw [← Real.sqrt_eq_rpow, show (40 : ℝ) = (↑(40:ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hpow
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hpow (by positivity :
    0 ≤ 2 * c * (l ^ 39)⁻¹))
  field_simp
  exact le_of_eq (by ring)

private theorem eventual_late {K : ℝ} (hK : 0 < K) :
    ∀ᶠ l : ℝ in atTop,
      ∀ S, S ≤ K * nextScale l ^ 41 → K * (S + 1) ≤ √(q l) := by
  have h := power_absorbed (K * (K + 1)) (5 / 4 * 41) (by norm_num : (0:ℝ) < 1 / 2)
  filter_upwards [eventually_ge_atTop 1, h] with l hl h
  have hp := zero_lt_one.trans_le hl
  have hone : 1 ≤ nextScale l := Real.one_le_rpow hl (by norm_num)
  have hsize : 1 ≤ nextScale l ^ 41 := one_le_pow₀ hone
  rw [← Real.sqrt_eq_rpow, Real.rpow_mul hp.le, show (41 : ℝ) = (↑(41:ℕ) : ℝ) by norm_num,
    Real.rpow_natCast] at h
  intro S hS
  refine le_trans ?_ h
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by unfold nextScale at *; linarith) hK.le

private theorem eventual_error {A : ℝ} :
    ∀ᶠ l : ℝ in atTop, 2 * exp (-(l ^ (1 / 10 : ℝ))) * q l ^ A ≤ epsilon l ^ 2 := by
  have h := log_losses (log 2) A 2 (by norm_num : (0:ℝ) < 1 / 10)
    (by norm_num : (1:ℝ)/12 < 1 / 10) (by norm_num : (0:ℝ) < 1)
  filter_upwards [eventually_gt_atTop 0, h] with l hl h
  have hq := q_pos l
  rw [epsilon_eq hl, ← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos hq _).ne',
    Real.log_mul (by norm_num) (Real.exp_pos _).ne', log_exp, log_rpow hq, log_pow, log_exp]
  norm_num
  linarith

/-- Uniform numerical hypotheses with no dependence on f, P, T, or the datum.
All constants in Lemma 5.2 may be fixed before increasing ℓ. -/
theorem eventual_requirements_at {A α c C lo hi τ K : ℝ}
    (ha : 0 < α) (ha' : α < 2) (hc : 0 < c) (hlo : 0 < lo)
    (hτ : 0 < τ) (hK : 0 < K) (hA : exponent α ≤ A) :
    ∀ᶠ l : ℝ in atTop, Requirements α c C lo hi τ K l (nextScale l) (q l) A := by
  have hreserve := power_absorbed (4 * C) 0 (sub_pos.mpr (exponent_strict ha ha'))
  have hT := power_absorbed 1 (5 / 4 * 40) (by norm_num : (0:ℝ) < 1)
  have hsmall := power_absorbed hi 2 (by norm_num : (0:ℝ) < 1)
  have hlower := power_absorbed (4 / (α * c^2)) 39 (by norm_num : (0:ℝ) < 1)
  have hslow := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 39)).eventually_ge_atTop
    (C / c^2 / (α/4))
  have hclose := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10))).eventually
    (ge_mem_nhds (by positivity : 0 < c / 4))
  filter_upwards [eventually_ge_atTop 1, tendsto_q.eventually_ge_atTop 4,
    tendsto_q.eventually_ge_atTop (lo⁻¹), tendsto_q.eventually_ge_atTop (4 * C),
    tendsto_q.eventually_gt_atTop (2 * hi), hreserve, hT, hsmall, hlower, hslow, hclose,
    eventual_join_bounds (A := A) hc hlo hτ, eventual_late hK, eventual_error (A := A)]
    with l hl hq hloQ hCQ htop hreserve hT hsmall hlower hslow hclose hjoin hlate herr
  have hp := zero_lt_one.trans_le hl
  have hQ := q_ge_one l
  rw [Real.rpow_zero, mul_one] at hreserve
  refine ⟨hA, hl, Real.one_le_rpow hl (by norm_num), hq, hloQ, hCQ, hreserve, ?_, ?_, ?_,
    fun _ hf => (hjoin _ hf.1).1, fun _ hf => (hjoin _ hf.1).2, hlate, ?_, ?_, ?_, herr⟩
  · rw [Real.rpow_mul hp.le, show (40 : ℝ) = (↑(40:ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, one_mul, Real.rpow_one] at hT
    exact hT
  · intro f hf
    rw [show (2 : ℝ) = (↑(2:ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_one] at hsmall
    exact (mul_le_mul_of_nonneg_right hf.2 (sq_nonneg l)).trans hsmall
  · intro f hf
    refine (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hf.2 (by norm_num : (0:ℝ) ≤ 2)) htop).trans_le ?_
    exact Real.self_le_rpow_of_one_le hQ ((by norm_num : (1:ℝ) ≤ 1005).trans
      ((exponent_large ha ha').trans hA))
  · intro P hP
    change exp (-(l ^ (1/10 : ℝ))) ≤ c / 4 at hclose
    linarith [le_mul_of_one_le_right hc.le hP]
  · rw [show (39 : ℝ) = (↑(39:ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hslow
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    exact (div_le_iff₀' (by positivity)).mp hslow
  · rw [show (39 : ℝ) = (↑(39:ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.rpow_one, div_mul_eq_mul_div] at hlower
    exact (div_le_iff₀' (by positivity)).mp hlower

theorem eventual_requirements {α c C lo hi τ K : ℝ}
    (ha : 0 < α) (ha' : α < 2) (hc : 0 < c) (hlo : 0 < lo)
    (hτ : 0 < τ) (hK : 0 < K) :
    ∀ᶠ l : ℝ in atTop, Requirements α c C lo hi τ K l (nextScale l) (q l) :=
  eventual_requirements_at ha ha' hc hlo hτ hK le_rfl

namespace Requirements

variable {α c C lo hi τ K l L Q A : ℝ}

section
variable (r : Requirements α c C lo hi τ K l L Q A)
include r

/-- Convert the comparison from the logarithmic derivative of λ into
the physical time bound (5.3). -/
theorem duration_bound {f P T a : ℝ} (hc : 0 < c) (hP : 0 < P)
    (hf : f ∈ Icc lo hi)
    (h : 2 * (c * P / l ^ 39) * (T - a) ≤ log (Q ^ A / f)) :
    T - a ≤ √Q / P := by
  have hl := zero_lt_one.trans_le r.l_ge
  apply (le_div_iff₀ hP).mpr
  have h' := h.trans (r.width f hf)
  have hmul := mul_le_mul_of_nonneg_right h' (pow_pos hl 39).le
  rw [mul_assoc (2 * c * _), mul_comm (√Q), ← mul_assoc (2 * c * _),
    mul_assoc (2 * c), inv_mul_cancel₀ (pow_pos hl 39).ne', mul_one] at hmul
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * c)
  convert hmul using 1
  field_simp

/-- Use the true integration interval [a,T] and the pointwise upper
bound on ν to verify the first condition in (Λ1). -/
theorem clock_bound {P T a : ℝ} {v : ℝ → ℝ} (hP : 0 < P)
    (ha : a ≤ T) (hd : T - a ≤ √Q / P)
    (hv : IntervalIntegrable v MeasureTheory.volume a T)
    (h : ∀ t ∈ Icc a T, v t ∈ Icc 0 (Q * P)) :
    |-(∫ t in a..T, v t)| ≤ Q ^ 2 := by
  have hQ : 1 ≤ Q := by linarith [r.Q_ge]
  have hp := zero_lt_one.trans_le hQ
  have hlo := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume)
    (f := v) ha (fun _ ht => (h _ ht).1)
  have hhi := intervalIntegral.integral_mono_on (g := fun _ => Q * P)
    ha hv intervalIntegrable_const (fun _ ht => (h _ ht).2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hhi
  rw [abs_neg, abs_of_nonneg hlo]
  refine hhi.trans ?_
  have hh := (le_div_iff₀ hP).mp hd
  have hs : √Q ≤ Q := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_self_of_one_le hQ (by norm_num)
  rw [mul_comm Q, ← mul_assoc, sq]
  exact mul_le_mul_of_nonneg_right (hh.trans hs) hp.le

/-- Uniform late bounds for the comparison speed. Only here is the
lower bound on the final frequency needed to estimate ν⁻¹. -/
theorem late_speed_at {f P ν lam : ℝ} (ha : 0 < α) (ha' : α < 2)
    (hlo : 0 < lo) (hf : lo ≤ f) (hP : 1 ≤ P)
    (hlam : lam ∈ Icc f (Q ^ A))
    (hv : ν = Q * P * (f / lam) ^ (α / 2)) :
    0 < ν ∧ ν ≤ Q * P ∧ P / ν ≤ Q ^ (A * (α / 2)) ∧ ν⁻¹ ≤ Q ^ A := by
  have hQ : 1 ≤ Q := by linarith [r.Q_ge]
  have hq := zero_lt_one.trans_le hQ
  have hp := zero_lt_one.trans_le hP
  have hfp := hlo.trans_le hf
  have hlp := hfp.trans_le hlam.1
  have hvp : 0 < ν := by rw [hv]; positivity
  have hvu : ν ≤ Q * P := by
    rw [hv]
    exact mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one (by positivity) ((div_le_one hlp).mpr hlam.1) (by positivity))
  have hpv : P / ν ≤ Q ^ (A * (α / 2)) := by
    have hratio : lam / f ≤ Q ^ (A + 1) := by
      rw [div_eq_mul_inv, Real.rpow_add_one hq.ne']
      exact mul_le_mul hlam.2 ((inv_anti₀ hlo hf).trans r.inv_lo)
        (by positivity) (by positivity)
    have hpow := Real.rpow_le_rpow (div_nonneg hlp.le hfp.le) hratio
      (by positivity : 0 ≤ α / 2)
    rw [← Real.rpow_mul hq.le, add_mul, one_mul] at hpow
    have hratio' : P / ν * Q = (lam / f) ^ (α / 2) := by
      rw [hv, show lam / f = (f / lam)⁻¹ by rw [inv_div], Real.inv_rpow (by positivity)]
      field_simp
    apply le_of_mul_le_mul_right _ hq
    rw [hratio', ← Real.rpow_add_one hq.ne']
    exact hpow.trans (Real.rpow_le_rpow_of_exponent_le hQ (by linarith))
  refine ⟨hvp, hvu, hpv, ?_⟩
  rw [← one_div]
  exact (div_le_div_of_nonneg_right hP hvp.le).trans (hpv.trans
    (Real.rpow_le_rpow_of_exponent_le hQ (by
      linarith only [exponent_large ha ha', exponent_slack ha ha' r.threshold])))

/-- The change from the Lipschitz shear b to the actual b_* costs at most
ε² in the strip clock. This follows from H2 and the ν⁻¹ estimate. -/
theorem shear_error {ν b bstar : ℝ} (hv : 0 < ν) (hvi : ν⁻¹ ≤ Q ^ A)
    (hb : |bstar - b| ≤ 2 * exp (-(l ^ (1 / 10 : ℝ)))) :
    |bstar / ν - b / ν| ≤ epsilon l ^ 2 := by
  rw [← sub_div, div_eq_mul_inv, abs_mul, abs_of_pos (inv_pos.mpr hv)]
  exact (mul_le_mul hb hvi (by positivity) (by positivity)).trans r.error

/-- Remove the small additive error in the Lipschitz approximation of b_*.
In particular this supplies strict positivity of the denominator b. -/
theorem shear_bounds {P b bstar : ℝ} (hP : 1 ≤ P)
    (hstar : bstar ∈ Icc (c * P) (C * P))
    (hb : |bstar - b| ≤ 2 * exp (-(l ^ (1 / 10 : ℝ)))) :
    b ∈ Icc (c * P / 2) (2 * C * P) := by
  have h := abs_le.mp (hb.trans (r.close P hP))
  constructor <;> linarith [h.1, h.2, hstar.1, hstar.2]

/-- The logarithmic derivative of b contributes at most one half of
the main term in B_s. The estimate is pointwise at each differentiability
time of the Lipschitz approximation. -/
theorem shear_derivative_error {P ν b db χ : ℝ}
    (hc : 0 < c) (hC : 1 ≤ C) (hP : 1 ≤ P) (hv : 0 < ν)
    (hb : c * P / 2 ≤ b)
    (hχ : c * P / l ^ 39 ≤ χ) (hdb : |db| ≤ C * P ^ 2 / l ^ 78) :
    |db / (b * ν)| ≤ α / 4 * (2 * χ / ν) := by
  have hl := zero_lt_one.trans_le r.l_ge
  have hp := zero_lt_one.trans_le hP
  have hbpos := lt_of_lt_of_le (by positivity) hb
  have hCp := zero_lt_one.trans_le hC
  rw [abs_div, abs_of_pos (mul_pos hbpos hv)]
  calc
    _ ≤ C * P ^ 2 / l ^ 78 / (c * P / 2 * ν) :=
      div_le_div₀ (by positivity) hdb (by positivity) (mul_le_mul_of_nonneg_right hb hv.le)
    _ = C / c^2 * (l^39)⁻¹ * (2 * (c * P / l ^ 39) / ν) := by
      field_simp
    _ ≤ _ := mul_le_mul r.slow
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hχ (by norm_num)) hv.le)
      (by positivity) ((by positivity : 0 ≤ C / c^2 * (l^39)⁻¹).trans r.slow)

/-- Numerical consequences of (H2) at one late physical time, including
the lower bounds used to recover the strict dissipative rate in (Λ1). -/
theorem coefficient_range_at {P ν b χ : ℝ}
    (ha : 0 < α) (ha' : α < 2)
    (hc : 0 < c) (hC : 1 ≤ C) (hP : 1 ≤ P)
    (hv : 0 < ν) (hvu : ν ≤ Q * P) (hpv : P / ν ≤ Q ^ (A * (α / 2)))
    (hb : b ∈ Icc (c * P / 2) (2 * C * P))
    (hχ : χ ∈ Icc (c * P / l ^ 39) (C * P / l ^ 39)) :
    c / (2 * Q) ≤ b / ν ∧ 2 * c / (Q * l ^ 39) ≤ 2 * χ / ν ∧
      b / ν + 2 * χ / ν ≤ Q ^ A := by
  have hl := zero_lt_one.trans_le r.l_ge
  have hp := zero_lt_one.trans_le hP
  have hCp := zero_lt_one.trans_le hC
  have hbpos := lt_of_lt_of_le (by positivity) hb.1
  have hχp := lt_of_lt_of_le (by positivity) hχ.1
  have hq : 0 < Q := by linarith [r.Q_ge]
  refine ⟨?_, ?_, ?_⟩
  · rw [show c / (2 * Q) = c * P / 2 / (Q * P) by field_simp]
    exact div_le_div₀ hbpos.le hb.1 hv hvu
  · rw [show 2 * c / (Q * l ^ 39) = 2 * (c * P / l ^ 39) / (Q * P) by field_simp]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hχ.1 (by norm_num)) hv hvu
  · have hχu := hχ.2.trans (div_le_self (by positivity) (one_le_pow₀ r.l_ge))
    calc
      _ ≤ 4 * C * (P / ν) := by
        rw [← add_div, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by linarith [hb.2]) hv.le
      _ ≤ Q ^ (A - A * (α / 2)) * Q ^ (A * (α / 2)) :=
        mul_le_mul (r.reserve.trans (Real.rpow_le_rpow_of_exponent_le
          (by linarith [r.Q_ge]) (exponent_slack ha ha' r.threshold))) hpv
            (by positivity) (by positivity)
      _ = Q ^ A := by rw [← Real.rpow_add hq, sub_add_cancel]

/-- Pointwise form of (Λ1). The two identities for dlam and dB are the
chain rule in the s clock. The last one is required only almost everywhere. -/
theorem derivative_bounds_at {P ν b db χ lam dlam dB : ℝ}
    (ha : 0 < α) (ha' : α < 2)
    (hc : 0 < c) (hC : 1 ≤ C) (hP : 1 ≤ P)
    (hv : 0 < ν) (hvu : ν ≤ Q * P) (hpv : P / ν ≤ Q ^ (A * (α / 2)))
    (hb : b ∈ Icc (c * P / 2) (2 * C * P))
    (hχ : χ ∈ Icc (c * P / l ^ 39) (C * P / l ^ 39))
    (hlam : lam ∈ Ioc 0 (Q ^ A))
    (hdb : |db| ≤ C * P ^ 2 / l ^ 78)
    (hml : dlam = -(2 * χ / ν) * lam)
    (hmB : dB = b / ν * (db / (b * ν) - α / 2 * (2 * χ / ν))) :
    dlam ≤ 0 ∧ Q ^ (-3 : ℝ) ≤ -dB ∧
      lam + b / ν + |dlam| + |dB| ≤ Q ^ (2 * A + 3) := by
  have hl := zero_lt_one.trans_le r.l_ge
  have hq : 0 < Q := by linarith [r.Q_ge]
  obtain ⟨hBl, hηl, hup⟩ := r.coefficient_range_at ha ha' hc hC hP hv hvu hpv hb hχ
  have hδ := abs_le.mp (r.shear_derivative_error hc hC hP hv hb.1 hχ.1 hdb)
  let B := b / ν
  let η := 2 * χ / ν
  let R := Q ^ A
  have hB : 0 < B := lt_of_lt_of_le (by positivity) hBl
  have hη : 0 < η := lt_of_lt_of_le (by positivity) hηl
  have hR : 1 ≤ R := Real.one_le_rpow (by linarith [r.Q_ge])
    (by linarith only [exponent_large ha ha',r.threshold])
  change B + η ≤ R at hup
  have hηu : η ≤ R := by linarith
  have hB' : B * (α / 4 * η) ≤ -dB := by
    rw [hmB, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (by unfold η; linarith [hδ.2]) hB.le
  have hB'' : -dB ≤ B * (2 * η) := by
    rw [hmB, ← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ hB.le
    change -(db / (b * ν) - α / 2 * η) ≤ 2 * η
    have hδ' : -(α / 4 * η) ≤ db / (b * ν) := hδ.1
    linarith only [hδ', mul_le_mul_of_nonneg_right ha'.le hη.le, hη.le]
  have hB0 : dB ≤ 0 := neg_nonneg.mp (le_trans (by positivity) hB')
  have hdlam : dlam ≤ 0 := by
    rw [hml]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη.le) hlam.1.le
  refine ⟨hdlam, ?_, ?_⟩
  · calc
      Q ^ (-3 : ℝ) = 1 / Q ^ 3 := by
        rw [Real.rpow_neg hq.le, show (3:ℝ) = (↑(3:ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, one_div]
      _ ≤ c / (2 * Q) * (α / 4 * (2 * c / (Q * l ^ 39))) := by
        field_simp
        linarith only [r.lower]
      _ ≤ B * (α / 4 * η) :=
        mul_le_mul hBl (mul_le_mul_of_nonneg_left hηl (by positivity)) (by positivity) hB.le
      _ ≤ -dB := hB'
  · rw [abs_of_nonpos hdlam, abs_of_nonpos hB0, hml, neg_mul, neg_neg]
    have hprod := mul_le_mul hηu hlam.2 hlam.1.le (zero_le_one.trans hR)
    have hpair : B * (2 * η) ≤ R * R := by
      nlinarith only [mul_self_le_mul_self (add_nonneg hB.le hη.le) hup, sq_nonneg B, sq_nonneg η]
    have hprod' := hB''.trans hpair
    have hRsq : R ≤ R * R := le_mul_of_one_le_left (zero_le_one.trans hR) hR
    change η * lam ≤ R * R at hprod
    change -dB ≤ R * R at hprod'
    change lam + B + η * lam + -dB ≤ _
    have hlu : lam ≤ R := hlam.2
    calc
      _ ≤ R * R * 4 := by linarith
      _ ≤ R * R * Q ^ (3:ℝ) := mul_le_mul_of_nonneg_left
        (r.Q_ge.trans (Real.self_le_rpow_of_one_le (by linarith [r.Q_ge]) (by norm_num)))
        (by positivity)
      _ = _ := by
        unfold R
        rw [← Real.rpow_add hq, ← Real.rpow_add hq, two_mul]


end

section
variable (r : Requirements α c C lo hi τ K l L Q)
include r

theorem late_speed {f P ν lam : ℝ} (ha : 0 < α) (ha' : α < 2)
    (hlo : 0 < lo) (hf : lo ≤ f) (hP : 1 ≤ P)
    (hlam : lam ∈ Icc f (Q ^ exponent α))
    (hv : ν = Q * P * (f / lam) ^ (α / 2)) :
    0 < ν ∧ ν ≤ Q * P ∧ P / ν ≤ Q ^ (1005 : ℝ) ∧ ν⁻¹ ≤ Q ^ exponent α := by
  simpa only [exponent_mul ha] using r.late_speed_at ha ha' hlo hf hP hlam hv

theorem coefficient_range {P ν b χ : ℝ}
    (ha : 0 < α) (ha' : α < 2)
    (hc : 0 < c) (hC : 1 ≤ C) (hP : 1 ≤ P)
    (hv : 0 < ν) (hvu : ν ≤ Q * P) (hpv : P / ν ≤ Q ^ (1005 : ℝ))
    (hb : b ∈ Icc (c * P / 2) (2 * C * P))
    (hχ : χ ∈ Icc (c * P / l ^ 39) (C * P / l ^ 39)) :
    c / (2 * Q) ≤ b / ν ∧ 2 * c / (Q * l ^ 39) ≤ 2 * χ / ν ∧
      b / ν + 2 * χ / ν ≤ Q ^ exponent α := by
  refine r.coefficient_range_at ha ha' hc hC hP hv hvu ?_ hb hχ
  rw [exponent_mul ha]
  exact hpv

theorem derivative_bounds {P ν b db χ lam dlam dB : ℝ}
    (ha : 0 < α) (ha' : α < 2)
    (hc : 0 < c) (hC : 1 ≤ C) (hP : 1 ≤ P)
    (hv : 0 < ν) (hvu : ν ≤ Q * P) (hpv : P / ν ≤ Q ^ (1005 : ℝ))
    (hb : b ∈ Icc (c * P / 2) (2 * C * P))
    (hχ : χ ∈ Icc (c * P / l ^ 39) (C * P / l ^ 39))
    (hlam : lam ∈ Ioc 0 (Q ^ exponent α))
    (hdb : |db| ≤ C * P ^ 2 / l ^ 78)
    (hml : dlam = -(2 * χ / ν) * lam)
    (hmB : dB = b / ν * (db / (b * ν) - α / 2 * (2 * χ / ν))) :
    dlam ≤ 0 ∧ Q ^ (-3 : ℝ) ≤ -dB ∧
      lam + b / ν + |dlam| + |dB| ≤ Q ^ (2 * exponent α + 3) := by
  refine r.derivative_bounds_at ha ha' hc hC hP hv hvu ?_ hb hχ hlam hdb hml hmB
  rw [exponent_mul ha]
  exact hpv

end

end Requirements

end GsqgSingular.StripTimes
