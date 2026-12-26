/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Diagonal series and the two-increment remainder in (nl:quad)

We keep the polynomial dependence on the arity separate from the
exponential dependence. This gives one radius for all finite jet orders,
with explicit constants on every smaller ball. No symmetry of the kernels
is required. The derivative is the actual Fréchet derivative.
-/

noncomputable section
open Filter Metric
open scoped ENNReal NNReal Topology
namespace GsqgSingular.Horizontal.Series

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {m : ℕ} {B A r : ℝ}
    {p : FormalMultilinearSeries ℂ X Y}

/-- The coefficient estimate produced by the total-order argument. -/
structure Bound (p : FormalMultilinearSeries ℂ X Y) (m : ℕ) (B A : ℝ) : Prop where
  B_nonneg : 0 ≤ B
  A_nonneg : 0 ≤ A
  coeff : ∀ n : ℕ, ‖p n‖ ≤ B * (n + 1 : ℝ)^m * A^n

/-- An explicit scalar majorant, used only when A r < 1. -/
def majorant (m : ℕ) (B A r : ℝ) : ℝ :=
  ∑' n : ℕ, B * (n + 1 : ℝ)^m * (A*r)^n

theorem summable_majorant (m : ℕ) (B : ℝ) (hB : 0 ≤ B) {s : ℝ}
    (hs : 0 ≤ s) (hs' : s < 1) :
    Summable (fun n : ℕ => B * (n + 1 : ℝ)^m * s^n) := by
  have hg := summable_pow_mul_geometric_of_norm_lt_one m
    (show ‖s‖ < 1 by rwa [Real.norm_of_nonneg hs])
  refine Summable.of_norm_bounded_eventually_nat (hg.mul_left (B * 2^m)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (by positivity), ← mul_assoc _ _ (s^n), mul_assoc B (2^m), ← mul_pow]
  have : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith) _) hB) (by positivity)

theorem norm_derivSeries (p : FormalMultilinearSeries ℂ X Y) (n : ℕ) :
    ‖p.derivSeries n‖ ≤ (n+1 : ℝ) * ‖p (n+1)‖ := by
  have hd : ‖p.derivSeries n‖ ≤ ‖p.changeOriginSeries 1 n‖ := by
    apply (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simp)
  unfold FormalMultilinearSeries.changeOriginSeries at hd
  refine (hd.trans (norm_sum_le Finset.univ
    (fun s : {s : Finset (Fin (1+n)) // s.card = n} =>
      p.changeOriginSeriesTerm 1 n s.val s.property))).trans_eq ?_
  simp only [FormalMultilinearSeries.norm_changeOriginSeriesTerm, Finset.sum_const,
    Finset.card_univ, Fintype.card_finset_len, Fintype.card_fin, Nat.add_comm 1 n,
    Nat.choose_succ_self_right, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [Nat.add_comm 1 n]

theorem Bound.deriv (hp : Bound p m B A) :
    Bound p.derivSeries (m+1) (B * 2^m * A) A := by
  have hb := hp.B_nonneg
  have ha := hp.A_nonneg
  refine ⟨by positivity, ha, fun n => ?_⟩
  refine (norm_derivSeries p n).trans ((mul_le_mul_of_nonneg_left
    (hp.coeff _) (by positivity : (0:ℝ) ≤ n+1)).trans ?_)
  have h : ((↑(n + 1) : ℝ) + 1)^m ≤ (2*(n+1 : ℝ))^m := by
    apply pow_le_pow_left₀ (by positivity)
    rw [Nat.cast_add, Nat.cast_one]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h hb) (pow_nonneg ha _)) (by positivity)).trans_eq ?_
  rw [mul_pow, pow_succ, pow_succ]
  ring

variable {x y : X}

theorem Bound.in_radius (hp : Bound p m B A) (hx : A*‖x‖ < 1) :
    ‖x‖ₑ < p.radius := by
  obtain ⟨s,hs,h⟩ : ∃ s : ℝ, ‖x‖ < s ∧ A*s < 1 := by
    rcases hp.A_nonneg.eq_or_lt with h|h
    · exact ⟨‖x‖+1, by linarith, by rw [← h, zero_mul]; norm_num⟩
    obtain ⟨s, h₁, h₂⟩ := exists_between ((lt_div_iff₀' h).mpr hx)
    exact ⟨s, h₁, (lt_div_iff₀' h).mp h₂⟩
  have hs' := (norm_nonneg _).trans hs.le
  let u : ℝ≥0 := ⟨s,hs'⟩
  have hu : (‖x‖₊ : ℝ≥0∞) < (u : ℝ≥0∞) := ENNReal.coe_lt_coe.mpr hs
  refine hu.trans_le (p.le_radius_of_summable (r := u) ?_)
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hs' _))
    ?_ (summable_majorant m B hp.B_nonneg (mul_nonneg hp.A_nonneg hs') h)
  intro n
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hp.coeff n) (pow_nonneg hs' _)

theorem Bound.sum_le (hp : Bound p m B A) (hr : A*r < 1) (hx : ‖x‖ ≤ r) :
    ‖p.sum x‖ ≤ majorant m B A r := by
  have hr' := (norm_nonneg _).trans hx
  have hs := summable_majorant m B hp.B_nonneg (mul_nonneg hp.A_nonneg hr') hr
  have h (n : ℕ) : ‖p n (fun _ => x)‖ ≤ B * (n + 1 : ℝ)^m * (A*r)^n := by
    refine ((p n).le_opNorm _).trans ?_
    rw [Fin.prod_const, mul_pow, ← mul_assoc]
    exact mul_le_mul (hp.coeff n) (pow_le_pow_left₀ (norm_nonneg _) hx n)
      (by positivity) ((norm_nonneg _).trans (hp.coeff n))
  have hn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h hs
  exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum h hs)

theorem sum_zero (hp : p 0 = 0) : p.sum 0 = 0 := by
  unfold FormalMultilinearSeries.sum
  rw [tsum_eq_single 0]
  · rw [hp]; rfl
  · intro n hn
    exact (p n).map_coord_zero ⟨0, Nat.pos_of_ne_zero hn⟩ rfl

/-- The majorant of the second derivative series. -/
def constant (m : ℕ) (B A r : ℝ) : ℝ :=
  majorant (m+2) (B * 2^m * A * 2^(m+1) * A) A r

theorem Bound.constant_nonneg (hp : Bound p m B A) (hr : 0 ≤ r) :
    0 ≤ constant m B A r :=
  tsum_nonneg fun n => mul_nonneg
    (mul_nonneg hp.deriv.deriv.B_nonneg (by positivity))
    (pow_nonneg (mul_nonneg hp.A_nonneg hr) _)

variable [CompleteSpace Y]

theorem Bound.analytic (hp : Bound p m B A) (hx : A*‖x‖ < 1) :
    AnalyticAt ℂ p.sum x :=
  (p.hasFPowerSeriesOnBall (zero_le.trans_lt (hp.in_radius hx))).analyticAt_of_mem
    (by simpa using hp.in_radius hx)

theorem Bound.deriv_lipschitz (hp : Bound p m B A) (hr : A*r < 1)
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖p.derivSeries.sum x - p.derivSeries.sum y‖ ≤ constant m B A r * ‖x-y‖ := by
  let : NormedSpace ℝ X := .restrictScalars ℝ ℂ X
  have hm (z : X) (hz : z ∈ closedBall (0 : X) r) : ‖z‖ ≤ r := by simpa using hz
  refine (convex_closedBall (0 : X) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f' := p.derivSeries.derivSeries.sum) ?_ ?_ (by simpa using hy) (by simpa using hx)
  · exact fun z hz => (FormalMultilinearSeries.hasFDerivAt_sum
      (hp.deriv.in_radius ((mul_le_mul_of_nonneg_left (hm z hz)
        hp.A_nonneg).trans_lt hr))).hasFDerivWithinAt
  · exact fun z hz => hp.deriv.deriv.sum_le hr (hm z hz)

/-- The two-increment estimate, uniform for every series with the given
coefficient constants. -/
theorem Bound.remainder (hp : Bound p m B A) (hr : A*r < 1) {F z₁ z₂ : X}
    (hz : ‖F‖ + (‖z₁‖ + ‖z₂‖) ≤ r) :
    ‖p.sum (F+z₁) - p.sum (F+z₂) - fderiv ℂ p.sum F (z₁-z₂)‖ ≤
      constant m B A r * (‖z₁‖ + ‖z₂‖) * ‖z₁-z₂‖ := by
  let : NormedSpace ℝ X := .restrictScalars ℝ ℂ X
  have hF : ‖F‖ ≤ r := le_trans (le_add_of_nonneg_right (by positivity)) hz
  have hF' := hp.in_radius ((mul_le_mul_of_nonneg_left hF hp.A_nonneg).trans_lt hr)
  let s := closedBall F (‖z₁‖ + ‖z₂‖)
  have hx (x : X) (h : x ∈ s) : ‖x-F‖ ≤ ‖z₁‖ + ‖z₂‖ := by
    simpa only [s, mem_closedBall, dist_eq_norm] using h
  have hy (x : X) (h : x ∈ s) : ‖x‖ ≤ r := by
    calc
      ‖x‖ = ‖F+(x-F)‖ := by congr 1; abel
      _ ≤ ‖F‖ + ‖x-F‖ := norm_add_le _ _
      _ ≤ r := (add_le_add le_rfl (hx x h)).trans hz
  have h₁ : F + z₁ ∈ s := by simp [s, mem_closedBall, dist_eq_norm]
  have h₂ : F + z₂ ∈ s := by simp [s, mem_closedBall, dist_eq_norm]
  rw [FormalMultilinearSeries.fderiv_sum hF', show z₁-z₂ = F+z₁-(F+z₂) from by abel]
  refine (convex_closedBall F _).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f' := p.derivSeries.sum) ?_ ?_ h₂ h₁
  · exact fun x h => (FormalMultilinearSeries.hasFDerivAt_sum
      (hp.in_radius ((mul_le_mul_of_nonneg_left (hy x h) hp.A_nonneg).trans_lt hr))).hasFDerivWithinAt
  · intro x h
    exact (hp.deriv_lipschitz hr (hy x h) hF).trans (mul_le_mul_of_nonneg_left
      (hx x h) (hp.constant_nonneg ((norm_nonneg _).trans hF)))

theorem Bound.tangent (hp : Bound p m B A) (hr : A*r < 1) (h₁ : p 1 = 0)
    (hx : ‖x‖ ≤ r) (z : X) :
    ‖fderiv ℂ p.sum x z‖ ≤ constant m B A r * ‖x‖ * ‖z‖ := by
  have h := hp.deriv_lipschitz hr hx
    (show ‖(0:X)‖ ≤ r by rw [norm_zero]; exact (norm_nonneg _).trans hx)
  rw [sum_zero (p.derivSeries_eq_zero (n := 0) h₁), sub_zero, sub_zero] at h
  rw [FormalMultilinearSeries.fderiv_sum
    (hp.in_radius ((mul_le_mul_of_nonneg_left hx hp.A_nonneg).trans_lt hr))]
  exact ((p.derivSeries.sum x).le_opNorm z).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

theorem Bound.quadratic (hp : Bound p m B A) (hr : A*r < 1) (h₀ : p 0 = 0)
    (h₁ : p 1 = 0) (hx : ‖x‖ ≤ r) :
    ‖p.sum x‖ ≤ constant m B A r * ‖x‖^2 := by
  have h := hp.remainder hr (F := 0) (z₁ := x) (z₂ := 0) (by simpa using hx)
  have hz := hp.in_radius (x := 0) (by simp)
  simpa [FormalMultilinearSeries.fderiv_sum hz, sum_zero h₀,
    sum_zero (p.derivSeries_eq_zero (n := 0) h₁), pow_two, mul_assoc] using h

end GsqgSingular.Horizontal.Series
