/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszSliceKernel

@[expose] public section

/-!
# The scalar block is the projection of the physical linearization

First compute the horizontal transform of the physical potential,
leaving all vertical dependence intact.
-/

noncomputable section
open Set MeasureTheory Real Filter
namespace GsqgSingular.Riesz
open GraphLevel (periodCell periodInterval)
open FourierUnique (character continuous_character)

variable {α δ L : ℝ} {n : ℤ} {f : Field}

def sliceJoint (α δ : ℝ) (f : Field) (n : ℤ) (Y x : ℝ) (q : Point) :=
  (verticalRow α δ Y q : ℂ) * ((f (x-δ*q.1,δ*q.2):ℂ) * character n x)

theorem sliceJoint_integrable (ha : 1 < α) (hu : α < 2) (hδ : 0 < δ)
    (hf : Continuous f) (L Y : ℝ) (n : ℤ) :
    Integrable (Function.uncurry (sliceJoint α δ f n Y))
      ((volume.restrict (Icc (-π) π)).prod (volume.restrict (periodCell L))) := by
  have hi : Integrable (fun q => (verticalRow α δ Y q:ℂ)) (volume.restrict (periodCell L)) :=
    (verticalRow_integrable ha hu hδ L Y).ofReal
  have h := hi.comp_snd (volume.restrict (Icc (-π) π))
  have hc : Continuous (fun w : ℝ × Point =>
      (f (w.1-δ*w.2.1,δ*w.2.2):ℂ) * character n w.1) :=
    (Complex.continuous_ofReal.comp (hf.comp (by fun_prop))).mul
      ((continuous_character n).comp continuous_fst)
  rw [Measure.prod_restrict] at h ⊢
  exact IntegrableOn.mul_continuousOn h hc.continuousOn
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))

theorem sliceJoint_first (ha : 1 < α) (hu : α < 2) (hL : 0 < L) (hδ : 0 < δ)
    (hper : δ*L = 2*π) (hf : SmoothPeriodic f) (n : ℤ) (Y x : ℝ) :
    ((δ^α:ℝ):ℂ) * ((Synthesis.potential α f (x,δ*Y):ℂ) * character n x) =
    ((δ^2:ℝ):ℂ) * ∫ q in periodCell L, sliceJoint α δ f n Y x q := by
  rw [← mul_assoc,← Complex.ofReal_mul,scaled_potential ha hu hL hδ hper hf,
    Complex.ofReal_mul,← integral_complex_ofReal,mul_assoc,← integral_mul_const]
  congr 1
  refine setIntegral_congr_fun (GraphLevel.measurable_periodCell _) fun q _ => ?_
  rw [sliceJoint,Complex.ofReal_mul,mul_assoc]

theorem sliceJoint_second (hp : Periodic f) (α δ Y : ℝ) (n : ℤ) (q : Point) :
    (∫ x in Icc (-π) π, sliceJoint α δ f n Y x q) =
      (verticalRow α δ Y q:ℂ) * wave (δ*n) q.1 * slice δ f n q.2 := by
  have he : wave n (δ*q.1) = wave (δ*n) q.1 := by
    rw [wave,wave]
    congr 1
    push_cast
    ring
  unfold sliceJoint
  rw [integral_const_mul,slice_translate hp,he,mul_assoc]

theorem slice_potential (ha : 1 < α) (hu : α < 2) (hL : 0 < L) (hδ : 0 < δ)
    (hper : δ*L = 2*π) (hn : n ≠ 0) (hf : SmoothPeriodic f) (Y : ℝ) :
    ((δ^α:ℝ):ℂ) * slice δ (Synthesis.potential α f) n Y =
      ((δ^2:ℝ):ℂ) * profileMode α L (δ*n) (slice δ f n) Y := by
  rw [slice,← integral_const_mul]
  simp_rw [sliceJoint_first ha hu hL hδ hper hf n Y,integral_const_mul]
  congr 1
  rw [integral_integral_swap (sliceJoint_integrable ha hu hδ hf.1.continuous L Y n)]
  simp_rw [sliceJoint_second hf.2]
  let J (q : Point) := (verticalRow α δ Y q:ℂ) * wave (δ*n) q.1 * slice δ f n q.2
  have hJ : Integrable J ((volume.restrict (periodInterval L)).prod
      (volume.restrict (periodInterval L))) := by
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    have hm : IsCompact (periodCell L) := isCompact_Icc.prod isCompact_Icc
    have hc : Continuous (fun q : Point => wave (δ*n) q.1) := by unfold wave; fun_prop
    exact ((verticalRow_integrable ha hu hδ L Y).ofReal.mul_continuousOn hc.continuousOn hm)
      |>.mul_continuousOn ((slice_continuous hf.1.continuous δ n).comp
        continuous_snd).continuousOn hm
  change (∫ q in periodCell L, J q) = _
  rw [periodCell,Measure.volume_eq_prod,← Measure.prod_restrict,integral_prod_symm _ hJ,
    profileMode]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (verticalRow_ae ha hu hL hδ hper hn Y)] with y hy
  simp only [J,integral_mul_const,hy]

end GsqgSingular.Riesz
