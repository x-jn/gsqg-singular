/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CrossDriftSeries
public import GsqgSingular.CrossFourierProduct

@[expose] public section

/-!
# The drift estimate against a continuous competitor

Only the background is differentiated. The integral uses ordinary Lebesgue
area on the cell, with the same coefficient as for two smooth solutions.
-/

noncomputable section
open MeasureTheory Set
open scoped ContDiff Real

namespace GsqgSingular.CrossDrift

variable {α : ℝ} {e W : Field} {V : Point → Point}

/-- The mean of the physical drift form as an absolutely convergent double sum. -/
theorem form_hasSum (he : Continuous e) (hW : SmoothPeriodic W)
    (hv : Continuous V) (hl : VelocityLaw α e V) :
    HasSum (DriftSum.term α (fourier e) (fourier W))
      (mean (fun x => e x * -(fderiv ℝ W x (V x))) : ℂ) := by
  let T : Field := fun x => -(fderiv ℝ W x (V x))
  have hc : Continuous T := ((hW.1.continuous_fderiv (by simp)).clm_apply hv).neg
  have h := (summable he hW hv hl).hasSum
  have ht : HasSum (fun k => fourier e k * fourier T (-k))
      (∑' x, DriftSum.term α (fourier e) (fourier W) x) :=
    h.prod_fiberwise (fun k => (transport_hasSum hW hv hl (-k)).mul_left (fourier e k))
  exact (ht.unique (CrossFourier.product he hc)) ▸ h

/-- The only factor involving a derivative of the reference scalar is its
Wiener seminorm of order α. The growth coefficient vanishes at α = 2. -/
theorem drift_estimate (hα : 1 < α) (hu : α ≤ 2) (he : Continuous e)
    (hW : SmoothPeriodic W) {V : Point → Point} (hv : Continuous V) (hl : VelocityLaw α e V) :
    |∫ x in cell, 2 * e x * -(fderiv ℝ W x (V x))| ≤
      (2 - α) * (wiener α W).toReal * ∫ x in cell, e x ^ 2 := by
  have h := DriftSum.paired (sub_nonneg.mpr hu) (abs_drift_le hα hu)
    (Parseval.parseval he) (Wiener.hasSum hα hu hW) (form_hasSum he hW hv hl)
  let c := ((2 * π) ^ 2)⁻¹
  have hc : 0 < c := by unfold c; positivity
  rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, ← two_mul] at h
  simp only [mean] at h
  simp_rw [mul_assoc (2 : ℝ) (e _)]
  rw [integral_const_mul]
  apply le_of_mul_le_mul_left _ hc
  rw [show ∀ u : ℝ, c * |u| = |c * u| from fun u => by rw [abs_mul, abs_of_pos hc]]
  convert h using 1
  · congr 1
    unfold c
    ring
  · unfold c
    ring

end GsqgSingular.CrossDrift
