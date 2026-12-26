/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GalerkinDefs
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

/-!
# Exact energy differentiation for a rectangular Galerkin projection

The support hypothesis applies to the evolving coefficients. Frequencies
outside the rectangle may occur in the quadratic right hand side. They
drop out of the pairing because the corresponding test coefficient is zero.
-/

noncomputable section
open Set
namespace GsqgSingular.Galerkin

variable {N : ℕ} {α S : ℝ} {c : Coeff}

theorem Supported.moments (h : Supported N c) : Synthesis.Moments c := by
  intro m
  apply summable_of_ne_finset_zero (s := box N)
  intro k hk
  simp [h k hk]

theorem Supported.hs_summable (h : Supported N c) (m : ℕ) :
    Summable (fun k => hsWeight m k * ‖c k‖ ^ 2) := by
  apply summable_of_ne_finset_zero (s := box N)
  intro k hk
  simp [h k hk]

theorem Supported.hsEnergy_eq_sum (h : Supported N c) (m : ℕ) :
    hsEnergy m c = ∑ k ∈ box N, hsWeight m k * ‖c k‖ ^ 2 := by
  exact tsum_eq_sum (s := box N) fun k hk => by simp [h k hk]

theorem Supported.rate_eq_sum (h : Supported N c) (α : ℝ) (m : ℕ) :
    energyRate α m c = ∑ k ∈ box N,
      2 * hsWeight m k * (star (c k) * rhs α c c k).re := by
  exact tsum_eq_sum (s := box N) fun k hk => by simp [h k hk]

theorem energy_nonneg (m : ℕ) (c : Coeff) : 0 ≤ hsEnergy m c :=
  tsum_nonneg fun k => by unfold hsWeight; positivity

theorem project_energy_le (N m : ℕ) (hc : Summable (fun k => hsWeight m k * ‖c k‖ ^ 2)) :
    hsEnergy m (project N c) ≤ hsEnergy m c := by
  have hs : Supported N (project N c) := fun k hk => by simp [project, hk]
  rw [hs.hsEnergy_eq_sum]
  refine le_trans (Finset.sum_le_sum ?_) (hc.sum_le_tsum (box N)
    (fun k _ => by unfold hsWeight; positivity))
  intro k hk
  simp [project, hk]

/-- A real scalar cutoff of the vector field multiplies the energy rate
by exactly the same scalar. No derivative of the cutoff occurs. -/
theorem energy_scaled_deriv {a : Orbit} (hs : ∀ t ∈ Icc 0 S, Supported N (a t))
    (m : ℕ) {t : ℝ} (ht : t ∈ Icc 0 S) {g : ℝ}
    (hd : ∀ k : Mode, HasDerivWithinAt (fun r => a r k)
      ((g : ℂ) * project N (rhs α (a t) (a t)) k) (Icc 0 S) t) :
    HasDerivWithinAt (fun r => hsEnergy m (a r)) (g * energyRate α m (a t)) (Icc 0 S) t := by
  rw [(hs t ht).rate_eq_sum, Finset.mul_sum]
  apply HasDerivWithinAt.congr_of_mem (f := fun r =>
    ∑ k ∈ box N, hsWeight m k * ‖a r k‖ ^ 2) _ (fun r hr => (hs r hr).hsEnergy_eq_sum m) ht
  apply HasDerivWithinAt.fun_sum (A := fun k r => hsWeight m k * ‖a r k‖ ^ 2)
  intro k hk
  refine ((hd k).norm_sq.const_mul (hsWeight m k)).congr_deriv ?_
  rw [Complex.inner, project, ite_eq_left hk, mul_assoc, mul_comm (rhs α (a t) (a t) k),
    Complex.mul_re (g : ℂ), Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.star_def]
  ring

theorem Truncated.energy_deriv {a : Orbit} (h : Truncated α S N c a)
    (m : ℕ) {t : ℝ} (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (fun r => hsEnergy m (a r))
      (energyRate α m (a t)) (Icc 0 S) t := by
  have hd (k : Mode) : HasDerivWithinAt (fun r => a r k)
      (((1 : ℝ) : ℂ) * project N (rhs α (a t) (a t)) k) (Icc 0 S) t := by
    simpa only [Complex.ofReal_one, one_mul] using h.deriv t ht k
  simpa only [one_mul] using energy_scaled_deriv h.supported m ht hd

theorem Truncated.energy_continuous {a : Orbit} (h : Truncated α S N c a) (m : ℕ) :
    ContinuousOn (fun r => hsEnergy m (a r)) (Icc 0 S) :=
  fun _ ht => (h.energy_deriv m ht).continuousWithinAt

end GsqgSingular.Galerkin
