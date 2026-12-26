/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandForm
public import Mathlib.Basic.Real.Sign
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

/-!
# A smooth compactly supported frozen strip

We first normalize a bump on the positive interval. Its square is the
probability density used by the quadratic forms. Reflection supplies
the second interval and a smooth even scalar with a flat maximum.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped ContDiff
namespace GsqgSingular.Band

/-- The positive component of the bump. -/
structure Bump (ε : ℝ) (φ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  nonneg : ∀ y, 0 ≤ φ y
  active : ∀ y, φ y ≠ 0 ↔ |y-1| < ε
  normalized : (∫ y, φ y ^ 2) = 1

variable {ε q R : ℝ} {φ : ℝ → ℝ}

theorem bump_exists (hε : 0 < ε) : ∃ φ : ℝ → ℝ, Bump ε φ := by
  let f : ContDiffBump (1:ℝ) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  let M : ℝ := ∫ y, f y ^ 2
  have hi : Integrable (fun y => f y ^ 2) := by
    have hc : HasCompactSupport (fun y => f y ^ 2) := by
      simp only [sq]
      exact f.hasCompactSupport.mul_right
    exact (f.continuous.pow 2).integrable_of_hasCompactSupport hc
  have hM : 0 < M := by
    refine integral_pos_of_integrable_nonneg_ne_zero (f.continuous.pow 2) hi
      (fun y => sq_nonneg _) (x := 1) ?_
    rw [f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le), one_pow]
    exact one_ne_zero
  have hs := sqrt_pos.mpr hM
  refine ⟨fun y => f y / √M, f.contDiff.div_const _, fun y => div_nonneg f.nonneg hs.le,
    fun y => ?_, ?_⟩
  · have he : f y ≠ 0 ↔ |y-1| < ε := by
      rw [← Function.mem_support, f.support_eq, Metric.mem_ball, Real.dist_eq]
    rw [div_ne_zero_iff]
    exact ⟨fun h => he.mp h.1, fun h => ⟨he.mpr h, hs.ne'⟩⟩
  · simp_rw [div_pow, sq_sqrt hM.le]
    rw [integral_div]
    exact div_self hM.ne'

theorem Bump.support (h : Bump ε φ) : Function.support φ ⊆ I ε := by
  intro y hy
  obtain ⟨hl,hr⟩ := abs_lt.mp ((h.active y).mp hy)
  exact ⟨by linarith, by linarith⟩

theorem Bump.compact (h : Bump ε φ) : HasCompactSupport φ :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc h.support

theorem Bump.integrable (h : Bump ε φ) : Integrable (fun y => φ y ^ 2) := by
  have hc : HasCompactSupport (fun y => φ y ^ 2) := by
    simp only [sq]
    exact h.compact.mul_right
  exact (h.smooth.continuous.pow 2).integrable_of_hasCompactSupport hc

def density (φ : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity fun y => ENNReal.ofReal (φ y ^ 2)

theorem Bump.probability (h : Bump ε φ) : IsProbabilityMeasure (density φ) := by
  constructor
  rw [density, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h.integrable (Eventually.of_forall fun _ => sq_nonneg _),
    h.normalized, ENNReal.ofReal_one]

theorem Bump.profile (h : Bump ε φ) : Profile ε (density φ) := by
  have hc : Continuous (fun y => φ y ^ 2) := h.smooth.continuous.pow 2
  constructor
  · rw [density, ae_withDensity_iff hc.measurable.ennreal_ofReal]
    refine Eventually.of_forall fun y hy => h.support (show φ y ≠ 0 from ?_)
    exact fun hz => hy (by simp [hz])
  · obtain ⟨C,hC⟩ := (show IsCompact (I ε) from isCompact_Icc).exists_bound_of_continuousOn
      hc.continuousOn
    refine ⟨max C 0, ?_⟩
    rw [density, ← withDensity_const]
    refine withDensity_mono (Eventually.of_forall fun y => ENNReal.ofReal_le_ofReal ?_)
    by_cases hy : φ y = 0
    · simpa only [hy,zero_pow (by decide : 2 ≠ 0)] using (le_max_right C (0:ℝ))
    · exact (le_trans (le_abs_self _) ((hC y (h.support hy)).trans (le_max_left _ _)))

def primitive (φ : ℝ → ℝ) (y : ℝ) : ℝ := ∫ z in (0:ℝ)..y, φ z ^ 2
def b (φ : ℝ → ℝ) (y : ℝ) : ℝ := 1 - primitive φ y - primitive φ (-y)
def evenBump (φ : ℝ → ℝ) (y : ℝ) : ℝ := φ y + φ (-y)

theorem Bump.primitive_deriv (h : Bump ε φ) (y : ℝ) : HasDerivAt (primitive φ) (φ y ^ 2) y := by
  have hc := h.smooth.continuous.pow 2
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem Bump.primitive_smooth (h : Bump ε φ) : ContDiff ℝ ∞ (primitive φ) := by
  rw [contDiff_infty_iff_deriv]
  exact ⟨fun y => (h.primitive_deriv y).differentiableAt, by
    rw [show deriv (primitive φ) = fun y => φ y ^ 2 from funext fun y => (h.primitive_deriv y).deriv]
    exact h.smooth.pow 2⟩

theorem Bump.b_smooth (h : Bump ε φ) : ContDiff ℝ ∞ (b φ) :=
  (contDiff_const.sub h.primitive_smooth).sub (h.primitive_smooth.comp contDiff_id.neg)

theorem Bump.b_deriv (h : Bump ε φ) (y : ℝ) : HasDerivAt (b φ) (φ (-y)^2 - φ y^2) y := by
  have hd := ((h.primitive_deriv y).const_sub 1).sub
    ((h.primitive_deriv (-y)).comp y (hasDerivAt_id' y).neg)
  convert hd using 1
  · rfl
  · ring

theorem b_even (φ : ℝ → ℝ) : Function.Even (b φ) := by
  intro y
  unfold b
  rw [neg_neg]
  ring

theorem Bump.primitive_left (h : Bump ε φ) (hε : ε ≤ 1/10) {y : ℝ}
    (hy : y ≤ 1 - ε) : primitive φ y = 0 := by
  unfold primitive
  refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun z hz => ?_)
  have hz' : z ≤ 1 - ε := hz.2.trans (max_le (by linarith) hy)
  have he : φ z = 0 := by
    by_contra hn
    linarith [(abs_lt.mp ((h.active z).mp hn)).1]
  simp [he]

theorem Bump.primitive_right (h : Bump ε φ) (hε : ε ≤ 1/10) {y : ℝ}
    (hy : 1 + ε ≤ y) : primitive φ y = 1 := by
  unfold primitive
  rw [intervalIntegral.integral_eq_integral_of_support_subset, h.normalized]
  intro z hz
  have he : φ z ≠ 0 := fun he => hz (by simp [he])
  have hm := h.support he
  exact ⟨by linarith [hm.1], hm.2.trans hy⟩

theorem Bump.plateau (h : Bump ε φ) (hε : ε ≤ 1/10) {y : ℝ}
    (hy : |y| ≤ 1 - ε) : b φ y = 1 := by
  unfold b
  rw [h.primitive_left hε ((le_abs_self y).trans hy),
    h.primitive_left hε ((neg_le_abs y).trans hy)]
  ring

theorem Bump.outer_zero (h : Bump ε φ) (hε : ε ≤ 1/10) {y : ℝ}
    (hy : 1 + ε ≤ |y|) : b φ y = 0 := by
  have hz (x : ℝ) (hx : 1+ε ≤ x) : b φ x = 0 := by
    rw [b, h.primitive_right hε hx, h.primitive_left hε (by linarith)]
    ring
  rcases le_abs.mp hy with h₁ | h₂
  · exact hz y h₁
  · rw [← b_even φ y]
    exact hz (-y) h₂

theorem Bump.b_compact (h : Bump ε φ) (hε : ε ≤ 1/10) : HasCompactSupport (b φ) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(1+ε)) (b := 1+ε))
  intro y hy
  exact abs_le.mp (le_of_not_gt fun h' => hy (h.outer_zero hε h'.le))

theorem Bump.left_zero (h : Bump ε φ) (hε : ε ≤ 1/10) {y : ℝ} (hy : y ≤ 0) : φ y = 0 := by
  by_contra h'
  linarith [(h.support h').1]

theorem Bump.even_smooth (h : Bump ε φ) : ContDiff ℝ ∞ (evenBump φ) :=
  h.smooth.add (h.smooth.comp contDiff_id.neg)

theorem evenBump_even (φ : ℝ → ℝ) : Function.Even (evenBump φ) := by
  intro y
  simp [evenBump, add_comm]

theorem Bump.even_active (h : Bump ε φ) (hε : ε ≤ 1/10) (y : ℝ) :
    evenBump φ y ≠ 0 ↔ abs (|y| - 1) < ε := by
  rcases le_total 0 y with hy | hy
  · rw [evenBump, h.left_zero hε (neg_nonpos.mpr hy), add_zero, abs_of_nonneg hy]
    exact h.active y
  rw [evenBump, h.left_zero hε hy, zero_add, abs_of_nonpos hy]
  exact h.active (-y)

theorem Bump.b_sign (h : Bump ε φ) (hε : ε ≤ 1/10) (y : ℝ) :
    HasDerivAt (b φ) (-(Real.sign y) * (evenBump φ y) ^ 2) y := by
  have hd := h.b_deriv y
  rcases lt_trichotomy y 0 with hy | hy | hy
  · simpa [Real.sign_of_neg hy, evenBump, h.left_zero hε hy.le] using hd
  · subst y
    simpa using hd
  · simpa [Real.sign_of_pos hy, evenBump, h.left_zero hε (neg_nonpos.mpr hy.le)] using hd

end GsqgSingular.Band
