/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphKernelLinear
public import GsqgSingular.GraphKernelSynthesis
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

/-!
# The undisturbed graph potential

In displacement coordinates the zero input is a convolution of the
fixed smooth signed density with an integrable primitive. Thus the
constant term has no horizontal dependence and all its vertical
derivatives extend to the four endpoints.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff
namespace GsqgSingular.GraphKernel
open Horizontal.VerticalJet
open GraphLevel (signedDensity)

variable {α c ε σ : ℝ} {φ χ p : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {F : Point → ℝ}

def baseKernel (α c : ℝ) (χ : ℝ → ℝ) (z : Point) : ℝ :=
  -(χ z.1 * primitive (potential α c) z.1 z.2)

theorem baseKernel_integrable (ha : 1 < α) (hb : α < 2) (c : ℝ)
    (hχ : Measurable χ) (hbχ : ∀ r, |χ r| ≤ 1) : Integrable (baseKernel α c χ) strip := by
  have hm : Measurable (baseKernel α c χ) :=
    ((hχ.comp measurable_fst).mul (GraphLevel.full_kernel ha hb c).measurable_primitive).neg
  have hI : Integrable (fun z : Point => ∫ t in Icc (-3:ℝ) 3, |potential α c z.1 t|)
      strip := (potential_integrable_slice ha hb c 3).comp_fst _
  have hs : ∀ᵐ z ∂strip, z.2 ∈ Icc (-3:ℝ) 3 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
  refine hI.mono' hm.aestronglyMeasurable ?_
  filter_upwards [hs, ae_axis 3] with z hz hr
  rw [baseKernel,norm_neg,norm_mul,Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hbχ _)).trans ?_
  rw [primitive]
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  have hg : IntegrableOn (potential α c z.1) (Icc (-3:ℝ) 3) :=
    (potential_continuous α c hr).integrableOn_Icc
  exact integral_mono_measure (Measure.restrict_mono_set _ (uIoc_subset_uIcc.trans
    (uIcc_subset_Icc (by norm_num : (0:ℝ) ∈ Icc (-3:ℝ) 3) hz)))
    (Eventually.of_forall fun _ => norm_nonneg _) hg.norm

def baseline (F : Point → ℝ) (p : ℝ → ℝ) (y : ℝ) :=
  ∫ z, p (y-z.2) * F z ∂strip

theorem baseline_integrable (hI : Integrable F strip) (hp : Continuous p)
    (hs : HasCompactSupport p) (y : ℝ) :
    Integrable (fun z : Point => p (y-z.2) * F z) strip := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hp
  have hm : Measurable (fun z : Point => p (y-z.2)) :=
    hp.measurable.comp (measurable_const.sub measurable_snd)
  exact (hI.norm.const_mul C).mono' (hm.aestronglyMeasurable.mul hI.1)
    (Eventually.of_forall fun z => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))

theorem baseline_derivative (hI : Integrable F strip) (hp : ContDiff ℝ ∞ p)
    (hs : HasCompactSupport p) (y : ℝ) :
    HasDerivAt (baseline F p) (baseline F (_root_.deriv p) y) y := by
  obtain ⟨hd,hc⟩ := contDiff_infty_iff_deriv.mp hp
  obtain ⟨C,hC⟩ := hs.deriv.exists_bound_of_continuous hc.continuous
  have hi := baseline_integrable hI hp.continuous hs
  have hi' := baseline_integrable hI hc.continuous hs.deriv
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x z => p (x-z.2) * F z)
    (F' := fun x z => _root_.deriv p (x-z.2) * F z)
    (s := univ) (x₀ := y) univ_mem (Eventually.of_forall fun x => (hi x).1)
    (hi y) (hi' y).1 (Eventually.of_forall fun z x _ => ?_) (hI.norm.const_mul C)
    (Eventually.of_forall fun z x _ => ?_)).2
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  · simpa only [Function.comp_def,mul_one] using
      (((hd (x-z.2)).hasDerivAt.comp x ((hasDerivAt_id' x).sub_const z.2)).mul_const (F z))

theorem baseline_smooth (hI : Integrable F strip) (hp : ContDiff ℝ ∞ p)
    (hs : HasCompactSupport p) : ContDiff ℝ ∞ (baseline F p) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing p with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun y => (baseline_derivative hI hp hs y).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun y => (baseline_derivative hI hp hs y).differentiableAt,by simp,?_⟩
    rw [show _root_.deriv (baseline F p) = baseline F (_root_.deriv p) from
      funext fun y => (baseline_derivative hI hp hs y).deriv]
    exact ih (contDiff_infty_iff_deriv.mp hp).2 hs.deriv

theorem signed_compact (h : Band.Bump ε φ) : HasCompactSupport (signedDensity φ) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace (domain ε))) ?_
  intro t ht
  by_contra hn
  exact ht (signed_support h hn)

set_option maxHeartbeats 500000 in
theorem baseline_eq (ha : 1 < α) (hb : α < 2) (h : Band.Bump ε φ) (hε : ε ≤ 1/10)
    (hK : Agrees K α c χ) (hχ : Measurable χ) (hbχ : ∀ r, |χ r| ≤ 1)
    (σ X : ℝ) {y : ℝ} (hy : y ∈ domain ε) :
    GraphLevel.graphPotential K σ (signedDensity φ) 0 (X,y) =
      baseline (baseKernel α c χ) (signedDensity φ) y := by
  have hz : Small (domain ε) y 0 0 (displacement σ 0 (X,y)) := by
    rw [displacement_zero]
    exact small_zero _ _
  have he : graphDensity α c χ (signedDensity φ) y (displacement σ 0 (X,y)) =
      fun z => signedDensity φ (y-z.2) * baseKernel α c χ z := by
    funext z
    simp only [graphDensity,baseKernel,displacement_zero,Pi.zero_apply,add_zero,
      neg_mul,mul_neg,mul_assoc]
  have hi : Integrable (graphDensity α c χ (signedDensity φ) y (displacement σ 0 (X,y))) strip := by
    rw [he]
    exact baseline_integrable (baseKernel_integrable ha hb c hχ hbχ)
      (GraphLevel.signedDensity_smooth h).continuous (signed_compact h) y
  have hpot := graphPotential_eq_integral (x := (X,y)) (E := domain ε) (p := signedDensity φ)
    («ω» := σ) (f := 0) hK (fun _ ht => signed_support h ht) (domain_width hε hy) hz zero_le_one hi
  exact hpot.trans (congrArg (fun G : Point → ℝ => ∫ z, G z ∂strip) he)

theorem baseline_joint (ha : 1 < α) (hb : α < 2) (h : Band.Bump ε φ) (hε : ε ≤ 1/10)
    (hK : Agrees K α c χ) (hχ : Measurable χ) (hbχ : ∀ r, |χ r| ≤ 1) (σ : ℝ) :
    ContDiffOn ℝ ∞ (fun z : Point =>
      GraphLevel.graphPotential K σ (signedDensity φ) 0 (σ*z.1,z.2)) (univ ×ˢ domain ε) := by
  have hh := baseline_smooth (baseKernel_integrable ha hb c hχ hbχ)
    (GraphLevel.signedDensity_smooth h) (signed_compact h)
  refine (hh.comp (contDiff_snd (E := ℝ))).contDiffOn.congr ?_
  exact fun _ hz => baseline_eq ha hb h hε hK hχ hbχ _ _ hz.2

end GsqgSingular.GraphKernel
