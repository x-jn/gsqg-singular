/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothDefs
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

@[expose] public section

/-!
# Smoothness of the full background shear

The derivative falls on the compactly supported density. This proof
uses local integrability only and does not differentiate the diagonal
singularity of the kernel.
-/

noncomputable section
open Set MeasureTheory Filter Real
open scoped ContDiff
namespace GsqgSingular.Band
open Horizontal.VerticalJet

variable {ε q R B : ℝ} {φ : ℝ → ℝ} {ν : Measure ℝ}

theorem base_local (hq : q ∈ Ioo (0:ℝ) 1) : LocallyIntegrable (fun y : ℝ => base q |y|) := by
  refine locallyIntegrable_of_norm_le_rpow (α := q) (C := d q)
    (by simp) (by simpa using hq.2) ?_
    (((base_measurable q).comp (show Measurable (fun y : ℝ => |y|) by fun_prop)).aestronglyMeasurable)
  refine Eventually.of_forall fun y => ?_
  rw [norm_of_nonneg (base_nonneg hq (abs_nonneg y)),Real.norm_eq_abs,
    rpow_neg (abs_nonneg y),← div_eq_mul_inv]
  by_cases h : |y| = 0
  · simp [base,h,zero_rpow hq.1.ne']
  exact le_of_eq (ite_eq_right h)

theorem Bump.shear_smooth (h : Bump ε φ) (hq : q ∈ Ioo (0:ℝ) 1) :
    ContDiff ℝ ∞ (U (density φ) q) := by
  let F := fun z => φ z ^ 2
  let H := fun z : ℝ => base q |z|
  let L := ContinuousLinearMap.mul ℝ ℝ
  let A := convolution F H L volume
  have hc : HasCompactSupport F := by
    simp only [F,sq]
    exact h.compact.mul_right
  have hd : ContDiff ℝ ∞ F := h.smooth.pow 2
  have hi := base_local hq
  have hr : ContDiff ℝ ∞ A := hc.contDiff_convolution_left L hd hi
  have hI (t : ℝ) : Integrable (fun z => φ z ^ 2 * base q |t-z|) :=
    hc.convolutionExists_left L hd.continuous hi t
  have he : U (density φ) q = fun t => A t - A (-t) := by
    funext t
    rw [U,density,integral_withDensity_eq_integral_toReal_smul₀
      h.integrable.aemeasurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    change _ = (∫ z, φ z ^ 2 * base q |t-z|) - ∫ z, φ z ^ 2 * base q |-t-z|
    rw [← integral_sub (hI t) (hI (-t))]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,show -t-z = -(t+z) by ring,
      abs_neg,mul_sub]
  rw [he]
  exact hr.sub (hr.comp contDiff_id.neg)

theorem Profile.both_domain (p : Profile ε ν) : ∀ᵐ z ∂both ν, z ∈ domain ε := by
  refine ae_add_measure_iff.mpr ⟨p.strip.mono (fun z hz => Or.inr hz),
    (MeasurableEquiv.neg ℝ).measurableEmbedding.ae_map_iff.mpr ?_⟩
  filter_upwards [p.strip] with z hz
  change -z ∈ domain ε
  exact Or.inl ⟨by linarith [hz.2],by linarith [hz.1]⟩

theorem Scales.domain_abs (s : Scales q R ε) {z : ℝ} (hz : z ∈ domain ε) : |z| ≤ 2 := by
  rcases hz with hz | hz <;> rw [abs_le] <;> constructor <;> linarith [hz.1,hz.2,s.thin]

theorem shear_domain_gap [IsProbabilityMeasure ν] (s : Scales q R ε)
    (p : Profile ε ν) (hB : 0 ≤ B) {z : ℝ} (hz : z ∈ domain ε) :
    gap q R ≤ |U ν q z + B*z| := by
  have h₁ (t : ℝ) (ht : t ∈ I ε) : gap q R ≤ U ν q t + B*t :=
    (shear_gap s p ht).trans (le_add_of_nonneg_right (mul_nonneg hB
      (by linarith [(s.point ht).1])))
  rcases hz with hz | hz
  · have he := h₁ (-z) ⟨by linarith [hz.2],by linarith [hz.1]⟩
    rw [U_odd,mul_neg,← neg_add] at he
    exact he.trans (neg_le_abs _)
  exact (h₁ z hz).trans (le_abs_self _)

end GsqgSingular.Band
