/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CrossFourierProduct

@[expose] public section

/-!
# Divergence cancellation against continuous velocities

Orthogonality between the multiplier and its frequency gives an
integral identity without taking any derivative of the velocity.
-/

noncomputable section
open MeasureTheory
open scoped Real
namespace GsqgSingular.CrossFourier

/-- The velocity given by the Fourier law annihilates every periodic
continuously differentiable gradient in the integral pairing. -/
theorem cancellation {α : ℝ} {e f : Field} {v : Point → Point}
    (he : ContDiff ℝ 1 e) (hp : Periodic e) (hv : Continuous v) (hl : VelocityLaw α f v) :
    (∫ x in cell, fderiv ℝ e x (v x)) = 0 := by
  have hx := FourierDeriv.derivative_continuous he (1,0)
  have hy := FourierDeriv.derivative_continuous he (0,1)
  have hs := (product hv.fst hx).add (product hv.snd hy)
  have hzero : (mean (fun x => (v x).1 * fderiv ℝ e x (1,0)) : ℂ) +
      (mean (fun x => (v x).2 * fderiv ℝ e x (0,1)) : ℂ) = 0 := by
    apply hs.unique
    apply (hasSum_zero : HasSum (fun _ : Mode => (0 : ℂ)) 0).congr_fun
    intro k
    rw [(hl k).1, (hl k).2, FourierDeriv.fourier_fst he hp, FourierDeriv.fourier_snd he hp]
    simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
    ring
  rw [← Complex.ofReal_add, Complex.ofReal_eq_zero, mean, mean, ← mul_add] at hzero
  have hi : IntegrableOn (fun x => (v x).1 * fderiv ℝ e x (1,0)) cell :=
    (hv.fst.mul hx).continuousOn.integrableOn_compact Gradient.cell_compact
  have hj : IntegrableOn (fun x => (v x).2 * fderiv ℝ e x (0,1)) cell :=
    (hv.snd.mul hy).continuousOn.integrableOn_compact Gradient.cell_compact
  rw [← integral_add hi hj] at hzero
  rw [← (mul_eq_zero.mp hzero).resolve_left (by positivity)]
  apply integral_congr_ae
  filter_upwards with x
  exact EnergyUnique.gradient_components (fderiv ℝ e x) (v x)

/-- Taking the squared error as test function is legitimate even when
the advecting velocity has no known pointwise derivatives. -/
theorem transport_cancellation {α : ℝ} {e f : Field} {v : Point → Point}
    (he : ContDiff ℝ 1 e) (hp : Periodic e) (hv : Continuous v) (hl : VelocityLaw α f v) :
    (∫ x in cell, 2 * e x * fderiv ℝ e x (v x)) = 0 := by
  have hsq : Periodic (fun x => e x ^ 2) := by
    intro x k
    exact congrArg (fun a : ℝ => a ^ 2) (hp x k)
  rw [← cancellation (he.pow 2) hsq hv hl]
  apply integral_congr_ae
  filter_upwards with x
  rw [((he.differentiable (by simp) x).hasFDerivAt.pow 2).fderiv]
  change _ = ((2 : ℕ) • e x ^ (2 - 1)) * fderiv ℝ e x (v x)
  simp [two_mul]

end GsqgSingular.CrossFourier
