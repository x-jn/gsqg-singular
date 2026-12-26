/- Jianuo Xu, 2026. CC BY 4.0. Adapted from x-jn/gsqg-blowup,
   Gsqg/FirstScale.lean, commit 5315524442723829cee65b04dccfa85617ac1f0a. -/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Scale and time interfaces for the first strip

For 1 < α < 2 the period is the one in `st:firstscales`, with M = 5.
The original choice below one is retained separately. The frequency
`lam` is the value of λ_f at L⁻⁴⁰. None of the thresholds in this file
depends on a strip datum.
-/

noncomputable section
namespace GsqgSingular.FirstScale
open Set

/-- The integer loss in the first periodic strip. -/
def lossOrder (α : ℝ) : ℕ := ⌈4 + 2 / (2 - α)⌉₊

/-- Exponent B₀ in the first period. -/
def periodLoss (α : ℝ) : ℝ := 10 * (40 * (lossOrder α : ℝ) * (5 + 1) + 100)

/-- The singular range uses q = α − 1. -/
def waveExponent (α : ℝ) : ℝ :=
  if 1 < α then (3 * periodLoss α + 500) / (α - 1) else 200 / α

def countExponent (α : ℝ) : ℝ := 1 + waveExponent α

def waveCount (α L : ℝ) : ℕ := ⌈L ^ waveExponent α⌉₊

theorem waveExponent_large {α : ℝ} (ha : 0 < α) (ha' : α < 2) :
    200 ≤ waveExponent α ∧ 200 ≤ waveExponent α * α := by
  by_cases h : 1 < α
  · have hB : 0 ≤ periodLoss α := by unfold periodLoss; positivity
    have he : 200 ≤ waveExponent α := by
      rw [waveExponent, ite_eq_left h, le_div_iff₀ (sub_pos.mpr h)]
      linarith
    exact ⟨he, he.trans (le_mul_of_one_le_right ((by norm_num : (0:ℝ) ≤ 200).trans he) h.le)⟩
  · rw [waveExponent, ite_eq_right h, div_mul_cancel₀ _ ha.ne']
    exact ⟨(le_div_iff₀ ha).mpr (by linarith), le_rfl⟩

theorem waveExponent_q {α : ℝ} (h : 1 < α) :
    waveExponent α * (α - 1) = 3 * periodLoss α + 500 := by
  rw [waveExponent, ite_eq_left h, div_mul_cancel₀ _ (sub_pos.mpr h).ne']

/-- The added one in C_N absorbs rounding, uniformly for L ≥ 2. -/
theorem waveCount_bounds {α L : ℝ} (ha : 0 < α) (ha' : α < 2) (hL : 2 ≤ L) :
    1 ≤ countExponent α ∧ L ≤ (waveCount α L : ℝ) ∧
      (waveCount α L : ℝ) ≤ L ^ countExponent α := by
  have hL' : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have he : 1 ≤ waveExponent α := by linarith [(waveExponent_large ha ha').1]
  have hbase : L ≤ L ^ (waveExponent α) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL' he
  have hbase1 := hL'.trans hbase
  refine ⟨by unfold countExponent; linarith, hbase.trans (Nat.le_ceil _), ?_⟩
  rw [countExponent, Real.rpow_add hL0, Real.rpow_one]
  calc
    (waveCount α L : ℝ) ≤ L ^ (waveExponent α) + 1 :=
      (Nat.ceil_lt_add_one (zero_le_one.trans hbase1)).le
    _ ≤ 2 * L ^ (waveExponent α) := by linarith
    _ ≤ L * L ^ (waveExponent α) := mul_le_mul_of_nonneg_right hL (zero_le_one.trans hbase1)

/-- Rounding produces a positive integer, so δ₁ and a₁ are positive. -/
theorem first_amplitude_pos {α L lam : ℝ}
    (ha : 0 < α) (ha' : α < 2) (hL : 2 ≤ L) (hlam : 0 < lam) :
    0 < waveCount α L ∧ 0 < lam / (waveCount α L : ℝ) ∧
      0 < (lam / (waveCount α L : ℝ)) ^ α := by
  have hN : 0 < (waveCount α L : ℝ) :=
    lt_of_lt_of_le (by linarith) (waveCount_bounds ha ha' hL).2.1
  have hδ := div_pos hlam hN
  exact ⟨by exact_mod_cast hN, hδ, Real.rpow_pos_of_pos hδ _⟩

/-- The lower bound on a₁ in Lemma 6.10(iii) uses the lower frequency
bound. This explains why the upper bound alone would be insufficient. -/
theorem first_amplitude_lower {α L lam c : ℝ} (ha : 0 < α)
    (ha' : α < 2) (hL : 2 ≤ L) (hc : 0 < c) (hl : c ≤ lam) :
    c ^ α / L ^ (α * countExponent α) ≤ (lam / (waveCount α L : ℝ)) ^ α := by
  have hL0 : 0 < L := by linarith
  obtain ⟨_, hlo, hhi⟩ := waveCount_bounds ha ha' hL
  have hN := hL0.trans_le hlo
  rw [mul_comm α, Real.rpow_mul hL0.le, ← Real.div_rpow hc.le
    (Real.rpow_pos_of_pos hL0 _).le]
  exact Real.rpow_le_rpow (by positivity)
    (div_le_div₀ (hc.trans_le hl).le hl hN hhi) ha.le

/-- The physical period P of the torus gives period P N in the wave
coordinate x = λ_f X when X has period P/δ₁. The identity also applies to
fields in which the vertical coordinate and time have been fixed. -/
theorem first_period {E : Type*} {P lam : ℝ} {N : ℕ} {f : ℝ → E}
    (hf : Function.Periodic f (P / (lam / (N : ℝ)))) :
    Function.Periodic (fun x => f (x / lam)) (P * (N : ℝ)) := by
  intro x
  change f ((x + P * (N : ℝ)) / lam) = f (x / lam)
  rw [add_div, ← div_div_eq_mul_div]
  exact hf _

/-- The spectral gap for higher harmonics in the application of 2.12(ii).
The real-valued formulation also applies to |k| for integer k. -/
theorem higher_harmonic_gap {κ₀ lam k : ℝ}
    (hκ : 0 < κ₀) (hl : 3 * κ₀ / 4 ≤ lam) (hk : 2 ≤ |k|) :
    0 < min 1 (κ₀ / 2) ∧ min 1 (κ₀ / 2) ≤ 1 ∧ κ₀ + min 1 (κ₀ / 2) ≤ |lam * k| := by
  have hpos : 0 ≤ lam := by linarith
  refine ⟨lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
  rw [abs_mul, abs_of_nonneg hpos]
  linarith [mul_le_mul_of_nonneg_left hk hpos, min_le_right 1 (κ₀ / 2)]

/-- A period estimate retaining the exact real exponent. -/
theorem reciprocal_period {α L x C β : ℝ} (hL : 0 < L)
    (hx : 0 < x) (hxC : x ≤ C) (hβ : 0 < β) :
    (x / (waveCount α L : ℝ)) ^ β ≤ C ^ β / L ^ (waveExponent α * β) := by
  have hN : L ^ waveExponent α ≤ (waveCount α L : ℝ) := Nat.le_ceil _
  have hN0 := lt_of_lt_of_le (Real.rpow_pos_of_pos hL _) hN
  rw [Real.div_rpow hx.le hN0.le, Real.rpow_mul hL.le]
  exact div_le_div₀ (Real.rpow_pos_of_pos (hx.trans_le hxC) _).le
    (Real.rpow_le_rpow hx.le hxC hβ.le) (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hL _) _)
    (Real.rpow_le_rpow (Real.rpow_pos_of_pos hL _).le hN hβ.le)

/-- The q-th power of the reciprocal period pays for the periodic error
in the singular range. -/
theorem reciprocal_period_q {α L x C : ℝ} (ha : 1 < α) (hL : 0 < L)
    (hx : 0 < x) (hxC : x ≤ C) :
    (x / (waveCount α L : ℝ)) ^ (α - 1) ≤ C ^ (α - 1) / L ^ (3 * periodLoss α + 500) := by
  rw [← waveExponent_q ha]
  exact reciprocal_period hL hx hxC (sub_pos.mpr ha)

/-- Older polynomial error budgets follow in particular. -/
theorem reciprocal_period_bounds {α L x C : ℝ}
    (ha : 0 < α) (ha' : α < 2) (hL : 2 ≤ L) (hx : 0 < x) (hxC : x ≤ C) :
    (x / (waveCount α L : ℝ)) ^ α ≤ C ^ α / L ^ 200 ∧
    (x / (waveCount α L : ℝ)) ^ (1 + α) ≤ C ^ (1 + α) / L ^ 400 := by
  have hL' : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hC := hx.trans_le hxC
  have bound (β : ℝ) (hβ : 0 < β) (m : ℕ) (hm : (m : ℝ) ≤ waveExponent α * β) :
      (x / (waveCount α L : ℝ)) ^ β ≤ C ^ β / L ^ m := by
    refine (reciprocal_period hL0 hx hxC hβ).trans
      (div_le_div_of_nonneg_left (by positivity) (pow_pos hL0 _) ?_)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL' hm
  obtain ⟨h₁,h₂⟩ := waveExponent_large ha ha'
  constructor
  · apply bound α ha
    norm_num
    exact h₂
  · apply bound (1 + α) (by positivity)
    rw [mul_add, mul_one]
    norm_num
    linarith

/-- h = λ_f μ where μ = L⁻⁴⁰. -/
def growth (lam L : ℝ) : ℝ := lam / L ^ 40

/-- S = c₀ L / h. -/
def duration (c₀ lam L : ℝ) : ℝ := c₀ * L / growth lam L

theorem growth_mul_time {lam L : ℝ} (hL : 0 < L) :
    growth lam L * L ^ 40 = lam :=
  div_mul_cancel₀ _ (pow_pos hL _).ne'

/-- The two bounds of Lemma 2.11 control S in opposite directions.
Only the lower estimate on S is needed for the inclusion in (S4). -/
theorem duration_bounds {c₀ lam L c C : ℝ} (hL : 0 < L) (hc₀ : 0 < c₀)
    (hc : 0 < c) (hl : c ≤ lam) (hu : lam ≤ C) :
    c₀ * L ^ 41 / C ≤ duration c₀ lam L ∧
      duration c₀ lam L ≤ c₀ * L ^ 41 / c := by
  have hlam := hc.trans_le hl
  have hs : duration c₀ lam L = c₀ * L ^ 41 / lam := by
    rw [duration, growth, div_div_eq_mul_div, show 41 = 40 + 1 from rfl, pow_succ]
    ring
  rw [hs]
  exact ⟨div_le_div_of_nonneg_left (by positivity) hlam hu,
    div_le_div_of_nonneg_left (by positivity) hc hl⟩

/-- Explicit threshold in Lemma 7.1. It works simultaneously for all τ ≤ 1
and all frequencies in [c,C] once c₀ has been selected. -/
theorem late_window_subset {τ c₀ lam L c C : ℝ} (hτ : τ ≤ 1) (hc₀ : 0 < c₀)
    (hc : 0 < c) (hl : c ≤ lam) (hu : lam ≤ C) (hL : 2 * C / c₀ ≤ L) :
    Icc (-(2 * τ * L ^ 40)) 0 ⊆ Icc (-duration c₀ lam L) 0 := by
  have hC := (hc.trans_le hl).trans_le hu
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  have h : 2 * τ * L ^ 40 ≤ c₀ * L ^ 41 / C := by
    apply (le_div_iff₀ hC).2
    have hh : 2 * τ * C ≤ L * c₀ :=
      (show 2 * τ * C ≤ 2 * C by nlinarith).trans ((div_le_iff₀ hc₀).1 hL)
    convert mul_le_mul_of_nonneg_right hh (pow_pos hL0 40).le using 1 <;> ring
  exact Icc_subset_Icc (neg_le_neg (h.trans (duration_bounds hL0 hc₀ hc hl hu).1)) le_rfl

/-- Items 3, 5 and 7 in the order of constants. Only the prior lower
stretch bound and the upper frozen frequency bound enter these choices. -/
theorem outer_choices {α cH C : ℝ} (ha : 0 < α) (ha' : α < 2)
    (hcH : 0 < cH) (hcH' : cH ≤ 1) (hC : 0 < C) :
    let τ := min (1 / 2) (1 / (4 * C))
    let c₁ := (α * cH / 2) / 2
    let c₀ := c₁ / 16
    τ ∈ Ioc (0 : ℝ) (1 / 2) ∧ τ * (4 * C) ≤ 1 ∧
      c₁ ∈ Ioc (0 : ℝ) 1 ∧ c₀ ∈ Ioc (0 : ℝ) 1 := by
  have hτ : min (1 / 2) (1 / (4 * C)) ≤ 1 / (4 * C) := min_le_right _ _
  have hprod : α * cH ≤ 2 := (mul_le_of_le_one_right ha.le hcH').trans ha'.le
  exact ⟨⟨lt_min (by norm_num) (by positivity), min_le_left _ _⟩,
    (le_div_iff₀ (by positivity)).1 hτ, ⟨by positivity, by linarith⟩,
    ⟨by positivity, by linarith⟩⟩

/-- Lemma 6.8, step 6. The physical interval Iⱼ maps inside both the
derivative window and the final quarter of an e-folding time. -/
theorem stretch_window {ν : ℝ → ℝ} {t T τ H L lam C : ℝ}
    (hL : 0 < L) (hH : 0 < H) (hlam : 0 < lam) (hu : lam ≤ C)
    (hτ : τ ≤ 1 / (4 * C)) (ht : t ∈ Icc (T - τ * L ^ 40 / H) T)
    (hint : IntervalIntegrable ν MeasureTheory.volume t T)
    (hν : ∀ s ∈ Icc t T, ν s ∈ Icc 0 H) :
    -(∫ s in t..T, ν s) ∈
      Icc (-(2 * τ * L ^ 40)) 0 ∩ Icc (-(1 / (4 * growth lam L))) 0 := by
  have hC := hlam.trans_le hu
  have hnon := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume)
    (f := ν) ht.2 fun s hs => (hν s hs).1
  have hint' := intervalIntegral.integral_mono_on (g := fun _ => H)
    ht.2 hint intervalIntegrable_const (fun s hs => (hν s hs).2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint'
  have ht' : T - t ≤ τ * L ^ 40 / H := by linarith [ht.1]
  have hsize := hint'.trans ((le_div_iff₀ hH).1 ht')
  have hg : 0 < growth lam L := div_pos hlam (pow_pos hL _)
  have hτ' := hτ.trans (div_le_div_of_nonneg_left zero_le_one
    (by positivity) (mul_le_mul_of_nonneg_left hu (by norm_num)))
  have hlast : τ * L ^ 40 ≤ 1 / (4 * growth lam L) := by
    apply (le_div_iff₀ (by positivity)).2
    rw [show τ * L ^ 40 * (4 * growth lam L) =
      τ * (4 * (growth lam L * L ^ 40)) by ring, growth_mul_time hL]
    exact (le_div_iff₀ (by positivity)).1 hτ'
  exact ⟨⟨neg_le_neg (by linarith), neg_nonpos.mpr hnon⟩,
    neg_le_neg (hsize.trans hlast), neg_nonpos.mpr hnon⟩

/-- The first strip lives only on [-T,0] in the translated variable. -/
def firstWindow (τ T : ℝ) : Set ℝ :=
  Icc (-(2 * τ * T)) 0 ∩ Icc (-T) 0

/-- Exact maximal domain allowed by both inequalities, including τ > 1/2. -/
theorem firstWindow_eq {T : ℝ} (τ : ℝ) (hT : 0 ≤ T) :
    firstWindow τ T = Icc (-(min (2 * τ) 1 * T)) 0 := by
  ext s
  simp only [firstWindow, mem_inter_iff, mem_Icc]
  rw [min_mul_of_nonneg _ _ hT, one_mul, neg_inf, sup_le_iff]
  exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2, h.2⟩⟩

/-- Any estimate in Proposition 5.13(iv) applies to the full time
window in Hypothesis S₁(iii), including its two endpoints. -/
theorem firstWindow_to_physical {τ T s : ℝ} (hs : s ∈ firstWindow τ T) :
    s + T ∈ Icc 0 T := by
  obtain ⟨_, h₁, h₂⟩ := hs
  exact ⟨by linarith, by linarith⟩

/-- The time interval of (M2) translated by s(t) = t - T is contained
in the derivative window, and in [-T/2,0], for the outer value of τ. -/
theorem first_interval_image {T τ : ℝ}
    (hT : 0 ≤ T) (hτ : 0 < τ) (hτ' : τ ≤ 1 / 2) :
    (fun t => t - T) '' Icc ((1 - τ) * T) T ⊆
      firstWindow τ T ∩ Icc (-(T / 2)) 0 := by
  rintro s ⟨t, ⟨ht, ht'⟩, rfl⟩
  have h : 0 ≤ τ * T := mul_nonneg hτ.le hT
  have h' := mul_le_mul_of_nonneg_right hτ' hT
  exact ⟨⟨⟨by linarith, by linarith⟩, by constructor <;> linarith⟩,
    by constructor <;> linarith⟩

/-- Step 8 of Lemma 6.8. The first strip does not incur a long-time
exponential loss since hT = λ_f. The estimate is independent of L. -/
theorem first_amplitude_bounds {L lam C s r₀ : ℝ}
    (hL : 0 < L) (hlam : 0 < lam) (hu : lam ≤ C) (hr : 0 ≤ r₀)
    (hs : s ∈ Icc (-(L ^ 40)) 0) :
    Real.exp (-C) * r₀ ≤ r₀ * Real.exp (growth lam L * s) ∧
      r₀ * Real.exp (growth lam L * s) ≤ r₀ := by
  have hg : 0 < growth lam L := div_pos hlam (pow_pos hL _)
  have hlow := mul_le_mul_of_nonneg_left hs.1 hg.le
  rw [mul_neg, growth_mul_time hL] at hlow
  have hhigh := mul_nonpos_of_nonneg_of_nonpos hg.le hs.2
  have hb := Real.exp_le_exp.mpr ((neg_le_neg hu).trans hlow)
  exact ⟨by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hb hr,
    mul_le_of_le_one_right hr (Real.exp_le_one_iff.mpr hhigh)⟩

section TimeDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Proposition 5.13(iv) implies the derivative assertion in S₁(iii).
Translation is performed on the intersection defining the actual domain,
with within-derivatives at both endpoints. The statement applies directly
to matrix-valued functions. -/
theorem first_derivative_transfer {A D : ℝ → E} {T τ K : ℝ}
    (hA : ∀ t ∈ Icc 0 T, HasDerivWithinAt A (D t) (Icc 0 T) t)
    (hD : ∀ t ∈ Icc 0 T, ‖D t‖ ≤ K) :
    (∀ s ∈ firstWindow τ T, HasDerivWithinAt (fun u => A (u + T)) (D (s + T))
        (firstWindow τ T) s ∧ ‖D (s + T)‖ ≤ K) ∧
    ∀ s ∈ firstWindow τ T, ∀ u ∈ firstWindow τ T,
      ‖A (u + T) - A (s + T)‖ ≤ K * ‖u - s‖ := by
  constructor
  · intro s hs
    refine ⟨?_, hD _ (firstWindow_to_physical hs)⟩
    have htrans : HasDerivWithinAt (fun u => u + T) 1 (firstWindow τ T) s :=
      (hasDerivWithinAt_id s (firstWindow τ T)).add_const T
    have hmap : MapsTo (fun u => u + T) (firstWindow τ T) (Icc 0 T) :=
      fun _ hu => firstWindow_to_physical hu
    simpa only [one_smul, Function.comp_def] using
      (hA _ (firstWindow_to_physical hs)).scomp s htrans hmap
  · intro s hs u hu
    simpa only [add_sub_add_right_eq_sub] using
      (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le hA hD
        (firstWindow_to_physical hs) (firstWindow_to_physical hu)

/-- The derivative bound on the whole growth interval from (S4)
of Proposition 5.1 gives the required Lipschitz bound in Hypothesis S.
The scale constant is unchanged. -/
theorem late_derivative_transfer {A D : ℝ → E} {τ c₀ lam L c C K : ℝ}
    (hτ : τ ≤ 1) (hc₀ : 0 < c₀) (hc : 0 < c) (hl : c ≤ lam) (hu : lam ≤ C)
    (hL : 2 * C / c₀ ≤ L)
    (hA : ∀ t ∈ Icc (-duration c₀ lam L) 0, HasDerivWithinAt A (D t)
      (Icc (-duration c₀ lam L) 0) t)
    (hD : ∀ t ∈ Icc (-duration c₀ lam L) 0, ‖D t‖ ≤ K / L ^ 78) :
    (∀ t ∈ Icc (-(2 * τ * L ^ 40)) 0,
      HasDerivWithinAt A (D t) (Icc (-(2 * τ * L ^ 40)) 0) t ∧ ‖D t‖ ≤ K / L ^ 78) ∧
    ∀ s ∈ Icc (-(2 * τ * L ^ 40)) 0, ∀ t ∈ Icc (-(2 * τ * L ^ 40)) 0,
      ‖A t - A s‖ ≤ K / L ^ 78 * ‖t - s‖ := by
  have hsub := late_window_subset hτ hc₀ hc hl hu hL
  refine ⟨fun t ht => ⟨(hA t (hsub ht)).mono hsub, hD t (hsub ht)⟩, ?_⟩
  exact fun _ hs _ ht =>
    (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hA hD (hsub hs) (hsub ht)

end TimeDerivative

/-- Replace any thresholds ℓ(m) in Proposition 5.1(S3) by nondecreasing
ones before converting from ℓ to L. Order zero uses the unit bound on
the datum and does not require a scale restriction. -/
def cumulativeThreshold (threshold : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m+1 => max (cumulativeThreshold threshold m) (threshold (m+1))

theorem cumulativeThreshold_mono (threshold : ℕ → ℝ) :
    Monotone (cumulativeThreshold threshold) :=
  monotone_nat_of_le_succ fun _ => le_max_left _ _

/-- The new threshold controls all estimates up to order m with no
dependence on the datum or strip index. -/
theorem threshold_transfer (threshold : ℕ → ℝ) :
    ∃ cutoff : ℕ → ℝ, Monotone cutoff ∧ cutoff 0 = 0 ∧
      ∀ (m : ℕ) (l : ℝ), 0 ≤ l → cutoff m ≤ l ^ (5 / 4 : ℝ) →
        ∀ i ≤ m, 0 < i → threshold i ≤ l := by
  have hmono := cumulativeThreshold_mono threshold
  have hpos (i : ℕ) : 0 ≤ cumulativeThreshold threshold i :=
    hmono (Nat.zero_le i)
  refine ⟨fun i => cumulativeThreshold threshold i ^ (5 / 4 : ℝ),
    fun i j hij => Real.rpow_le_rpow (hpos i) (hmono hij) (by norm_num), ?_, ?_⟩
  · exact Real.zero_rpow (by norm_num)
  intro m l hl hcut i hi hi0
  have h : cumulativeThreshold threshold m ≤ l :=
    (Real.rpow_le_rpow_iff (hpos m) hl (by norm_num : (0 : ℝ) < 5 / 4)).mp hcut
  refine le_trans ?_ ((hmono hi).trans h)
  cases i with
  | zero => exact False.elim (lt_irrefl _ hi0)
  | succ i => exact le_max_right _ _

open Filter Topology

/-- A spatial gradient of a strip profile vanishes on the open plateau
and the open exterior. No differentiability hypothesis is needed here. -/
theorem gradient_in_band {W : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hin : ∀ z : ℝ × ℝ, |z.2| ≤ 3 / 4 → W z = 1)
    (hout : ∀ z : ℝ × ℝ, 5 / 4 ≤ |z.2| → W z = 0)
    (hne : fderiv ℝ W p ≠ 0) : 3 / 4 ≤ |p.2| ∧ |p.2| ≤ 5 / 4 := by
  have hc : Continuous (fun z : ℝ × ℝ => |z.2|) := continuous_snd.abs
  constructor
  · by_contra! h
    have he : W =ᶠ[𝓝 p] fun _ => (1 : ℝ) :=
      (hc.continuousAt.eventually (gt_mem_nhds h)).mono fun z hz => hin z (le_of_lt hz)
    exact hne (he.fderiv_eq.trans (fderiv_const_apply _))
  · by_contra! h
    have he : W =ᶠ[𝓝 p] fun _ => (0 : ℝ) :=
      (hc.continuousAt.eventually (lt_mem_nhds h)).mono fun z hz => hout z (le_of_lt hz)
    exact hne (he.fderiv_eq.trans (fderiv_const_apply _))

/-- In (S1), replacing local exterior fields by any extensions does not
change their product with the gradient. The cutoff box is needed for V₀,
and the strict separation from the source band is needed for V₁. -/
theorem exterior_product_eq {W : ℝ × ℝ → ℝ} {V₀ V₁ U₀ U₁ : ℝ × ℝ → ℝ × ℝ}
    {p : ℝ × ℝ} {R γ : ℝ} (hR : 1 ≤ R) (hγ : γ ≤ 1 / 16) (hp : |p.1| ≤ R / 2)
    (hin : ∀ z : ℝ × ℝ, |z.2| ≤ 3 / 4 → W z = 1)
    (hout : ∀ z : ℝ × ℝ, 5 / 4 ≤ |z.2| → W z = 0)
    (hbox : ∀ z : ℝ × ℝ, |z.1| ≤ 2 * R → |z.2| ≤ 2 * R → V₀ z = U₀ z)
    (hfar : ∀ z : ℝ × ℝ, 2 * γ < |z.2| → V₁ z = U₁ z) :
    fderiv ℝ W p (V₀ p + V₁ p) = fderiv ℝ W p (U₀ p + U₁ p) := by
  by_cases h : fderiv ℝ W p = 0
  · simp [h]
  obtain ⟨hl, hu⟩ := gradient_in_band hin hout h
  rw [hbox p (by linarith) (by linarith), hfar p (by linarith)]

/-- The three entry estimates in (6.11), `ou:S4`. The error argument
allows the first strip estimate with error zero to be reused. -/
def entryBounds (c C r err a₁₂ a₁₁ a₂₁ : ℝ) : Prop :=
  c ≤ a₁₂ ∧ a₁₂ ≤ C ∧ |a₁₁| ≤ C * r + err ∧
    c * r - err ≤ a₂₁ ∧ a₂₁ ≤ C * r + err

theorem entryBounds.weaken {c C c' C' r e e' a b d : ℝ}
    (h : entryBounds c C r e a b d) (hr : 0 ≤ r)
    (hlo : c' ≤ c) (hhi : C ≤ C') (he : e ≤ e') :
    entryBounds c' C' r e' a b d := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  have hu := add_le_add (mul_le_mul_of_nonneg_right hhi hr) he
  exact ⟨hlo.trans h₁, h₂.trans hhi, h₃.trans hu,
    (sub_le_sub (mul_le_mul_of_nonneg_right hlo hr) he).trans h₄, h₅.trans hu⟩

/-- A single pair of constants in (S4) for both strips, independent of
all scale choices made after Propositions 5.1 and 5.13. -/
theorem common_entry_constants {c C c₁ C₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁)
    (hC : c ≤ C) :
    0 < min c c₁ ∧ min c c₁ ≤ max C C₁ ∧
      ∀ r L a b d : ℝ, 0 ≤ r →
        (entryBounds c C r (1 / L ^ 400) a b d ∨ entryBounds c₁ C₁ r 0 a b d) →
        entryBounds (min c c₁) (max C C₁) r (1 / L ^ 400) a b d := by
  refine ⟨lt_min hc hc₁, (min_le_left _ _).trans (hC.trans (le_max_left _ _)), ?_⟩
  intro r L a b d hr h
  rcases h with h | h
  · exact h.weaken hr (min_le_left _ _) (le_max_left _ _) le_rfl
  · exact h.weaken hr (min_le_right _ _) (le_max_right _ _) (by positivity)


end GsqgSingular.FirstScale
