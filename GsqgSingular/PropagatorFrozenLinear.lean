module

public import GsqgSingular.PropagatorFrozen

@[expose] public section

/-! # Linearity of the split right inverse -/

noncomputable section
namespace GsqgSingular.Propagator

open Set MeasureTheory Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : ℝ → E →L[ℝ] E} {a b t : ℝ} {F G : ℝ → E}
    (hA : ContinuousOn A (Icc a b)) (P : E →L[ℝ] E)
    (hF : IntervalIntegrable F volume a b)

/-- The subtraction rule used in contracting the frozen iteration. -/
theorem frozen_sub (hG : IntervalIntegrable G volume a b) (ht : t ∈ Icc a b) :
    frozen hA P hF t - frozen hA P hG t = frozen hA P (hF.sub hG) t := by
  have h₁ := uIcc_subset_uIcc_left (Icc_subset_uIcc ht)
  have h₂ := uIcc_subset_uIcc_right (Icc_subset_uIcc ht)
  rw [frozen_eq hA P hF ht,frozen_eq hA P hG ht,frozen_eq hA P (hF.sub hG) ht,
    sub_sub_sub_comm]
  congr 1
  · rw [← intervalIntegral.integral_sub
      ((duhamel_integrable hA ht (hF.sub (map_integrable P hF))).mono_set h₁)
      ((duhamel_integrable hA ht (hG.sub (map_integrable P hG))).mono_set h₁)]
    apply intervalIntegral.integral_congr
    intro r _
    simp only [map_sub]
    abel
  · rw [← intervalIntegral.integral_sub
      ((duhamel_integrable hA ht (map_integrable P hF)).mono_set h₂)
      ((duhamel_integrable hA ht (map_integrable P hG)).mono_set h₂)]
    apply intervalIntegral.integral_congr
    intro r _
    simp only [map_sub]

theorem frozen_smul (c : ℝ) (ht : t ∈ Icc a b) :
    c • frozen hA P hF t = frozen hA P (hF.smul c) t := by
  rw [frozen_eq hA P hF ht,frozen_eq hA P _ ht]
  simp only [Pi.smul_apply,map_smul,← smul_sub,intervalIntegral.integral_smul]

end GsqgSingular.Propagator
