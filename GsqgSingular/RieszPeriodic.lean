/- Jianuo Xu. CC BY 4.0. The volume-of-cell formula adapts
   Gsqg/Plateau.lean by Jianuo Xu, x-jn/gsqg-blowup, commit
   5315524442723829cee65b04dccfa85617ac1f0a. -/
module

public import GsqgSingular.RieszPlaneTransform

@[expose] public section

/-!
# The mean-zero periodic Green function

Average a translation difference of the plane kernel over one period.
The resulting planar function is in L¹. Its lattice sum has the required
Fourier multiplier, with the zero mode removed by the averaging.
-/

noncomputable section
open Set Filter MeasureTheory Real
namespace GsqgSingular.Riesz

variable {α : ℝ}

def balanced (α : ℝ) (z : Point) : ℝ :=
  ((2 * π)^2)⁻¹ * ∫ w in cell, planeDiff α w z

theorem balanced_measurable (α : ℝ) : Measurable (balanced α) := by
  have hm : Measurable (Function.uncurry (planeDiff α)) := by
    unfold Function.uncurry planeDiff G GraphKernel.potential
    fun_prop
  exact measurable_const.mul
    (hm.stronglyMeasurable.integral_prod_left' (μ:=volume.restrict cell)).measurable

theorem balanced_integrable (ha : 1 < α) (hb : α < 2) : Integrable (balanced α) :=
  (planeDiff_prod ha hb).integral_prod_right.const_mul _

theorem cell_area : volume.real cell = (2 * π)^2 := by
  have h : 0 ≤ π - -π := sub_nonneg.mpr (neg_nonpos.mpr pi_pos.le |>.trans pi_pos.le)
  rw [measureReal_def,cell,Icc_prod_eq,Measure.volume_eq_prod,Measure.prod_prod,
    Real.volume_Icc,ENNReal.toReal_mul,ENNReal.toReal_ofReal h]
  ring

private theorem mean_remove (α : ℝ) (k : Mode) :
    ((((2 * π)^2)⁻¹:ℝ):ℂ) *
      (∫ w in cell, (1 - Shift.phase k w) * (symbol α k:ℂ)) = (symbol α k:ℂ) := by
  by_cases hk : k = 0
  · simp [hk,symbol]
  have h₁ : IntegrableOn (fun _ : Point => (1:ℂ)) cell :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  have h₂ : IntegrableOn (Shift.phase k) cell := (Shift.continuous_phase k).continuousOn.integrableOn_compact
    (show IsCompact cell from isCompact_Icc)
  rw [integral_mul_const,integral_sub h₁ h₂,Shift.integral_phase hk,sub_zero,
    setIntegral_const,cell_area,Complex.real_smul,mul_one,← mul_assoc,← Complex.ofReal_mul,
    inv_mul_cancel₀ (by positivity),Complex.ofReal_one,one_mul]

theorem balanced_transform (ha : 1 < α) (hb : α < 2) (k : Mode) :
    (∫ z, (balanced α z:ℂ) * Shift.phase k z) = (symbol α k:ℂ) := by
  let F := fun w z => (planeDiff α w z:ℂ) * Shift.phase k z
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict cell).prod (volume : Measure Point)) := by
    have hi := planeDiff_prod ha hb
    refine hi.norm.mono' (hi.ofReal.aestronglyMeasurable.mul
      ((Shift.continuous_phase k).comp continuous_snd).aestronglyMeasurable)
        (Eventually.of_forall fun z => ?_)
    simp [Function.uncurry,F,phase_norm]
  calc
    _ = ((((2 * π)^2)⁻¹:ℝ):ℂ) * (∫ z, ∫ w in cell, F w z) := by
      unfold balanced F
      simp only [Complex.ofReal_mul,mul_assoc,integral_mul_const,integral_complex_ofReal,
        integral_const_mul]
    _ = _ := by
      rw [← integral_integral_swap hi]
      unfold F
      simp_rw [planeDiff_transform ha hb]
      exact mean_remove α k

/-- The physical period is 2π in both variables. Convolution uses
ordinary area measure, without a further factor of (2π)⁻². -/
def periodicGreen (α : ℝ) : Field := images (balanced α)

theorem periodicGreen_summable (ha : 1 < α) (hb : α < 2) :
    ∀ᵐ z ∂volume.restrict cell, Summable (fun j : Mode => ‖balanced α (z+lattice j)‖) :=
  images_summable (balanced_integrable ha hb)

theorem periodicGreen_measurable (_ha : 1 < α) (_hb : α < 2) :
    Measurable (periodicGreen α) :=
  images_measurable (balanced_measurable α)

theorem periodicGreen_integrable (ha : 1 < α) (hb : α < 2) :
    LocallyIntegrable (periodicGreen α) volume :=
  images_locallyIntegrable (balanced_measurable α) (balanced_integrable ha hb)

theorem periodicGreen_periodic (_ha : 1 < α) (_hb : α < 2) : Periodic (periodicGreen α) :=
  images_periodic _

theorem periodicGreen_symbol (ha : 1 < α) (hb : α < 2) (k : Mode) :
    (∫ z in cell, (periodicGreen α z:ℂ) * Shift.phase k z) = (symbol α k:ℂ) :=
  (images_transform (balanced_integrable ha hb) k).trans (balanced_transform ha hb k)

theorem periodicGreen_zero (ha : 1 < α) (hb : α < 2) :
    (∫ z in cell, periodicGreen α z) = 0 := by
  simpa [symbol,Shift.phase,integral_complex_ofReal] using periodicGreen_symbol ha hb 0

end GsqgSingular.Riesz
