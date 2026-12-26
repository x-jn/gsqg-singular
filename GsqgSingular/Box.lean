/- Jianuo Xu, 2026. CC BY 4.0. Adapted from x-jn/gsqg-blowup,
   Gsqg/Box.lean and Gsqg/Scales.lean, commit 5315524442723829cee65b04dccfa85617ac1f0a. -/
module

public import GsqgSingular.Ladder
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Terminal-value problem ou:Bstar and the box comparison in Lemma 6.12.
For the lower bound, observe that (B−1)/g² has nonpositive derivative,
so no short-time case split is needed. -/

noncomputable section

open MeasureTheory Real Filter Set

namespace GsqgSingular.Box

/-- Closed-interval form of the scalar terminal-value problem.
Values at times outside the interval play no role in uniqueness. -/
def Solves (T q : ℝ) (χ B : ℝ → ℝ) : Prop :=
  B T = 1 ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt B (2 * χ t * B t - q^3) (Icc 0 T) t

/-- The integrating-factor formula for the horizontal box length B. -/
def length (T q : ℝ) (g : ℝ → ℝ) (t : ℝ) :=
  g t ^ 2 * (1 / g T ^ 2 + ∫ s in t..T, q^3 / g s ^ 2)

variable {T q : ℝ} {χ B g : ℝ → ℝ}

/-- Differentiating the integral only requires data on the closed interval. -/
theorem deriv_left {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun u => ∫ s in u..T, f s) (-f t) (Icc 0 T) t := by
  have hT := ht.1.trans ht.2
  let F := IccExtend hT ((Icc 0 T).domRestrict f)
  have hF : Continuous F :=
    continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp hf)
  have he : EqOn F f (Icc 0 T) := fun _ hx => IccExtend_of_mem hT _ hx
  have hD := intervalIntegral.integral_hasDerivAt_left (hF.intervalIntegrable t T)
    hF.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
  rw [← he ht]
  refine hD.hasDerivWithinAt.congr_of_mem ?_ ht
  intro u hu
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hu.2]
  exact he.symm.mono (Icc_subset_Icc hu.1 le_rfl)

/-- Existence for ou:Bstar. The expression is differentiable from within
the time interval even at the terminal time. -/
theorem length_solves (hT : 0 ≤ T) (q : ℝ)
    (hg : ∀ t ∈ Icc 0 T, 0 < g t)
    (hg' : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (χ t * g t) (Icc 0 T) t) :
    Solves T q χ (length T q g) := by
  constructor
  · have h := hg T ⟨hT, le_rfl⟩
    simp [length, h.ne']
  intro t ht
  have hp := hg t ht
  have hcont : ContinuousOn g (Icc 0 T) := fun s hs => (hg' s hs).continuousWithinAt
  have hc : ContinuousOn (fun s => q^3 / g s ^ 2) (Icc 0 T) :=
    continuousOn_const.div (hcont.pow 2) (fun s hs => pow_ne_zero 2 (hg s hs).ne')
  have hd := (deriv_left hc ht).const_add (1 / g T ^ 2)
  refine (((hg' t ht).fun_pow 2).fun_mul hd).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, length]
  field_simp
  ring

/-- Remove the time-dependent coefficient of the differential equation. -/
theorem normalized {B' t : ℝ} (hp : 0 < g t)
    (hg : HasDerivWithinAt g (χ t * g t) (Icc 0 T) t)
    (hB : HasDerivWithinAt B B' (Icc 0 T) t) :
    HasDerivWithinAt (fun s => B s / g s ^ 2)
      ((B' - 2 * χ t * B t) / g t ^ 2) (Icc 0 T) t := by
  refine (hB.fun_div (hg.fun_pow 2) (pow_ne_zero _ hp.ne')).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp

/-- Comparison at the final endpoint by the integrating factor. -/
theorem terminal_comparison {A B : ℝ → ℝ} {a b : ℝ → ℝ}
    (hg : ∀ t ∈ Icc 0 T, 0 < g t)
    (hg' : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (χ t * g t) (Icc 0 T) t)
    (ha : ∀ t ∈ Icc 0 T, HasDerivWithinAt A (a t) (Icc 0 T) t)
    (hb : ∀ t ∈ Icc 0 T, HasDerivWithinAt B (b t) (Icc 0 T) t)
    (hend : A T ≤ B T)
    (hres : ∀ t ∈ Icc 0 T, b t - 2 * χ t * B t ≤ a t - 2 * χ t * A t) :
    ∀ t ∈ Icc 0 T, A t ≤ B t := by
  let F := fun s => (B s - A s) / g s ^ 2
  let d := fun s => ((b s - a s) - 2 * χ s * (B s - A s)) / g s ^ 2
  have hd : ∀ s ∈ Icc 0 T, HasDerivWithinAt F (d s) (Icc 0 T) s :=
    fun s hs => normalized (hg s hs) (hg' s hs) ((hb s hs).sub (ha s hs))
  have hmono : AntitoneOn F (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := d) (convex_Icc 0 T)
      (fun s hs => (hd s hs).continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).mono interior_subset) ?_
    intro s hs
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    linarith only [hres s (interior_subset hs)]
  intro t ht
  have hT : T ∈ Icc (0:ℝ) T := ⟨ht.1.trans ht.2, le_rfl⟩
  have hf : 0 ≤ F T := div_nonneg (sub_nonneg.mpr hend) (sq_nonneg _)
  have h := hf.trans (hmono ht hT ht.2)
  exact sub_nonneg.mp ((le_div_iff₀ (pow_pos (hg t ht) 2)).mp h |>.trans'
    (by simp))

theorem unique {A : ℝ → ℝ} (hg : ∀ t ∈ Icc 0 T, 0 < g t)
    (hg' : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (χ t * g t) (Icc 0 T) t)
    (ha : Solves T q χ A) (hb : Solves T q χ B) :
    EqOn A B (Icc 0 T) := by
  intro t ht
  exact le_antisymm
    (terminal_comparison hg hg' ha.2 hb.2 (by rw [ha.1, hb.1])
      (by intro s _; linarith) t ht)
    (terminal_comparison hg hg' hb.2 ha.2 (by rw [ha.1, hb.1])
      (by intro s _; linarith) t ht)

/-- Lower bound. The constant one is a supersolution forward in time. -/
theorem lower (hg : ∀ t ∈ Icc 0 T, 0 < g t)
    (hg' : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (χ t * g t) (Icc 0 T) t)
    (hb : Solves T q χ B) (hχ : ∀ t ∈ Icc 0 T, 2 * χ t ≤ q^3) :
    ∀ t ∈ Icc 0 T, 1 ≤ B t := by
  refine terminal_comparison (A := fun _ => 1) (a := fun _ => 0)
    hg hg' (fun _ _ => hasDerivWithinAt_const _ _ _) hb.2 hb.1.ge ?_
  intro t ht
  linarith only [hχ t ht]

/-- Upper bound using the ratio between the lengths at t and any later time. -/
theorem upper (hq : 0 ≤ q) (hg : ∀ t ∈ Icc 0 T, 0 < g t)
    (hg' : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (χ t * g t) (Icc 0 T) t)
    (hgr : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc t T, g t ≤ 2 * g s)
    (hb : Solves T q χ B) {t : ℝ} (ht : t ∈ Icc 0 T) :
    B t ≤ 4 + 4 * T * q^3 := by
  have hT := ht.1.trans ht.2
  have hsub : Icc t T ⊆ Icc 0 T := Icc_subset_Icc ht.1 le_rfl
  have hratio : ∀ s ∈ Icc t T, g t ^ 2 ≤ 4 * g s ^ 2 := by
    intro s hs
    nlinarith only [pow_le_pow_left₀ (hg t ht).le (hgr t ht s hs) 2]
  have hp : 0 < g T := hg T ⟨hT, le_rfl⟩
  have h₁ : g t ^ 2 * (1 / g T ^ 2) ≤ 4 := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (pow_pos hp _)]
    exact hratio T ⟨ht.2, le_rfl⟩
  have h₂ : g t ^ 2 * (∫ s in t..T, q^3 / g s ^ 2) ≤ 4 * T * q^3 := by
    have hc : ContinuousOn g (Icc t T) :=
      fun s hs => ((hg' s (hsub hs)).mono hsub).continuousWithinAt
    have hint : IntervalIntegrable (fun s => g t ^ 2 * (q^3 / g s ^ 2)) volume t T :=
      ContinuousOn.intervalIntegrable_of_Icc ht.2
        (continuousOn_const.mul (continuousOn_const.div (hc.pow 2)
          (fun s hs => pow_ne_zero 2 (hg s (hsub hs)).ne')))
    rw [← intervalIntegral.integral_const_mul]
    calc
      _ ≤ ∫ _ in t..T, 4 * q^3 := by
        refine intervalIntegral.integral_mono_on ht.2 hint intervalIntegrable_const ?_
        intro s hs
        rw [← mul_div_assoc, div_le_iff₀ (pow_pos (hg s (hsub hs)) _)]
        linarith only [mul_le_mul_of_nonneg_right (hratio s hs)
          (show 0 ≤ q^3 by positivity)]
      _ ≤ _ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        linarith only [mul_nonneg ht.1 (show 0 ≤ q^3 by positivity)]
  rw [unique hg hg' hb (length_solves hT q hg hg') ht, length, mul_add]
  exact add_le_add h₁ h₂

open GsqgSingular.Ladder

/-- The conditions on Q, T and fixed constants in the transport estimates
of `ou:traj` and `ou:C3`. -/
private theorem transport_scales (K : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ n : ℕ,
      exp 1 ≤ Q b (n+1) ∧ b ^ 40 ≤ Q b (n+1) ^ (1/10 : ℝ) ∧
      b ^ 40 ≤ Q b (n+1) ∧ K ≤ Q b (n+1) ^ (2/9 : ℝ) := by
  have hq : Tendsto (fun x : ℝ => exp (log x ^ 2)) atTop atTop := by
    simpa only [Function.comp_def, pow_two] using Real.tendsto_exp_atTop.comp
      (Real.tendsto_log_atTop.atTop_mul_atTop₀ Real.tendsto_log_atTop)
  have hc := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/9)).comp hq
  obtain ⟨B, _, hB⟩ := comparison (N := 40) (by norm_num : (0:ℝ) < 1/10)
    (by norm_num : (0:ℝ) < 1)
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop B,
    all_strips (hq.eventually_ge_atTop (exp 1)), all_strips (hc.eventually_ge_atTop K)]
    with b hb hbB hq' hc' n
  have ht := (interface_bounds hb n).2.2.2
  rw [← Real.rpow_natCast, show (↑(40 : ℕ) : ℝ) = 40 by norm_num] at ht
  have hl : b ^ 40 ≤ Q b (n+1) ^ (1/10 : ℝ) := by
    rw [← Real.rpow_natCast, show (↑(40 : ℕ) : ℝ) = 40 by norm_num]
    exact ht.trans (by simpa using (hB b hbB n).1)
  exact ⟨hq' (n+1), hl,
    hl.trans (Real.rpow_le_self_of_one_le (one_le_Q _ _) (by norm_num)), hc' (n+1)⟩

/-- Both scalar comparisons are uniform in j. -/
theorem sizes (C : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ n : ℕ, 2*C*H b n ≤ Q b (n+1)^3 ∧
      4 + 4*b^40*Q b (n+1)^3 ≤ Q b (n+1)^4 := by
  filter_upwards [transport_scales (2*C), eventually_ge_atTop 8] with b hs hb n
  let q := Q b (n+1)
  have hp : 1 ≤ q := one_le_Q _ _
  have hq : 0 < q := Q_pos _ _
  constructor
  · calc
      _ ≤ q ^ (2/9 : ℝ) * q ^ (16/9 : ℝ) :=
        mul_le_mul (hs n).2.2.2 (Hp_bound (by linarith : 0 < b) n)
          (H_pos _ _).le (by positivity)
      _ = q ^ 2 := by rw [← Real.rpow_add hq]; norm_num
      _ ≤ q ^ 3 := pow_le_pow_right₀ hp (by norm_num)
  · have ht : 8 ≤ b ^ (40:ℕ) :=
      hb.trans (le_self_pow₀ (by linarith) (by norm_num))
    have h₂ : (b ^ 40)^2 ≤ q := by
      calc
        _ ≤ (q ^ (1/10 : ℝ)) ^ 2 := pow_le_pow_left₀ (by linarith) (hs n).2.1 _
        _ ≤ q := by
          rw [← Real.rpow_two, ← Real.rpow_mul hq.le]
          exact Real.rpow_le_self_of_one_le hp (by norm_num)
    have h₃ : 4 + 4*b^40 ≤ q := by
      nlinarith only [h₂, ht, sq_nonneg (b^40 - 8)]
    calc
      _ ≤ (4 + 4*b^40)*q^3 := by
        change 4 + 4*b^40*q^3 ≤ _
        linarith only [one_le_pow₀ (n := 3) hp]
      _ ≤ q*q^3 := mul_le_mul_of_nonneg_right h₃ (by positivity)
      _ = _ := by rw [← pow_succ']

/-- Lemma 6.12 (ou:Blem). Only the frame identity, the norm bound on χ
and the length comparison in (M1) enter the result. The bound holds for
any solution, including the one constructed by `length_solves`. -/
theorem ou_Blem (C : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ n : ℕ, ∀ g χ B : ℝ → ℝ,
      (∀ t ∈ Icc 0 (b^40), 0 < g t) →
      (∀ t ∈ Icc 0 (b^40), HasDerivWithinAt g (χ t * g t) (Icc 0 (b^40)) t) →
      (∀ t ∈ Icc 0 (b^40), |χ t| ≤ C * H b n) →
      (∀ t ∈ Icc 0 (b^40), ∀ s ∈ Icc t (b^40), g t ≤ p b n * g s) →
      Solves (b^40) (Q b (n+1)) χ B →
      ∀ t ∈ Icc 0 (b^40), 1 ≤ B t ∧ B t ≤ Q b (n+1)^4 := by
  filter_upwards [sizes C, Real.tendsto_log_atTop.eventually_ge_atTop 8,
    eventually_gt_atTop 0] with b hs hb hb' n g χ B hg hg' hχ hratio hB t ht
  constructor
  · refine lower hg hg' hB ?_ t ht
    intro s hs'
    linarith only [(le_abs_self (χ s)).trans (hχ s hs'), (hs n).1]
  · refine (upper (Q_pos _ _).le hg hg' ?_ hB ht).trans (hs n).2
    intro s hs' u hu
    exact (hratio s hs' u hu).trans (mul_le_mul_of_nonneg_right (p_bound hb hb' n)
      (hg u ⟨hs'.1.trans hu.1,hu.2⟩).le)

end GsqgSingular.Box
