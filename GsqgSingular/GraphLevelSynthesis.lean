/- Jianuo Xu, 2026. CC BY 4.0. The integral-series interchange follows
   GsqgSingular.GlobalEnergyConvolution for a kernel on the period cell. -/
module

public import GsqgSingular.PVKernel
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section

/-!
# From the Green kernel on the period cell to the Fourier multiplier

The symbol is normalized against area measure, exactly as in the
convolution. No pointwise Fourier expansion of the singular kernel
is needed.
-/

noncomputable section

namespace GsqgSingular.GraphLevel

open Set Filter MeasureTheory Synthesis
open scoped ContDiff Real ComplexConjugate

/-- The periodic Green kernel before the change of length scale. -/
structure TorusKernel (α : ℝ) (G : Field) : Prop where
  measurable : Measurable G
  locally : LocallyIntegrable G volume
  periodic : Periodic G
  multiplier : ∀ k : Mode, (∫ z in cell, (G z : ℂ) * Shift.phase k z) = (symbol α k : ℂ)

variable {α : ℝ} {G f : Field}

theorem TorusKernel.integrable (hG : TorusKernel α G) (hf : Continuous f) (x : Point) :
    IntegrableOn (fun q => G q * f (x-q)) cell :=
  (hG.locally.integrableOn_isCompact isCompact_Icc).mul_continuousOn
    (hf.comp (continuous_const.sub continuous_id)).continuousOn isCompact_Icc

/-- The physical convolution equals the exact potential used for the
Fourier velocity law, including its zero mode. -/
theorem TorusKernel.synthesize (hG : TorusKernel α G) (hf : SmoothPeriodic f) (x : Point) :
    (∫ q in cell, G q * f (x-q)) = Synthesis.potential α f x := by
  let F (k : Mode) (q : Point) := (G q : ℂ) * (fourier f k * basis k (x-q))
  have hI : IntegrableOn (fun q => (G q : ℂ)) cell :=
    (hG.locally.integrableOn_isCompact isCompact_Icc).ofReal
  have hi (k : Mode) : Integrable (F k) (volume.restrict cell) :=
    hI.mul_continuousOn (continuous_const.mul
      ((basis_smooth k).continuous.comp (continuous_const.sub continuous_id))).continuousOn
      isCompact_Icc
  have hs : Summable (fun k => ∫ q in cell, ‖F k q‖) := by
    simp only [F,norm_mul,basis_norm,mul_one,integral_mul_const]
    exact (moments hf).summable.mul_left _
  have ht (q : Point) : (∑' k, F k q) = ((G q * f (x-q) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul]
    exact ((PV.inversion_hasSum hf (x-q)).mul_left (G q : ℂ)).tsum_eq
  have hterm (k : Mode) :
      (∫ q in cell, F k q) = (symbol α k : ℂ) * fourier f k * basis k x := by
    have he : F k = fun q => ((G q : ℂ) * Shift.phase k q) * (fourier f k * basis k x) := by
      funext q
      unfold F
      rw [PV.basis_sub]
      ring
    rw [he,integral_mul_const,hG.multiplier]
    ring
  have hsym : Symmetric (fun k => (symbol α k : ℂ) * fourier f k) := by
    intro k
    simp only [map_mul,Complex.conj_ofReal,fourier_symmetric f k,Constant.symbol_neg]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Synthesis.potential,realSeries_eq hsym]
  simp_rw [← ht,← integral_tsum_of_summable_integral_norm hi hs,hterm]
  rfl

end GsqgSingular.GraphLevel
