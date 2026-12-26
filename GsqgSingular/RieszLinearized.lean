/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszLinearVelocity
public import GsqgSingular.RieszSteadyMatrix
public import GsqgSingular.GlobalEnergyPassive

@[expose] public section

/-!
# From a periodic scalar eigenfunction to the physical linearized PDE

The only spectral input is a pointwise eigenfunction identity with the
actual periodized convolution. Existence of such an eigenfunction is a
separate question. The nonlinear equation for a sum of the two fields
is not asserted here.
-/

noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace GsqgSingular.Riesz
open GraphKernel (phase)
open Synthesis (velocity)

variable {α δ L h ε : ℝ} {φ : ℝ → ℝ} {F : ℝ → ℂ} {n : ℤ}

def spectralIdentity (φ : ℝ → ℝ) (α L k h : ℝ) (F : ℝ → ℂ) : Prop :=
  ∀ Y : ℝ, (h:ℂ) * F Y = Complex.I * k *
    (-(shear φ α L Y:ℂ) * F Y +
      (densityDerivative φ L Y:ℂ) * profileMode α L k F Y)

def growth (h t : ℝ) := -2 * exp (h*t)

def perturbation (α δ h : ℝ) (n : ℤ) (F : ℝ → ℂ) : Path :=
  fun t => growth h t • angularWave α δ n F

def perturbationVelocity (α δ h : ℝ) (n : ℤ) (F : ℝ → ℂ) : Velocity :=
  fun t => growth h t • velocity α (angularWave α δ n F)

def Linearized (α : ℝ) (b : Field) (u : Point → Point) (w : Path) (v : Velocity) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry w) ∧ ContDiff ℝ ∞ (Function.uncurry v) ∧
  ∀ t : ℝ, Periodic (w t) ∧ Periodic (v t) ∧ mean (w t) = 0 ∧ Function.Even (w t) ∧
    VelocityLaw α (w t) (v t) ∧ ∀ z : Point, HasDerivAt (fun s => w s z)
      (-(fderiv ℝ (w t) z (u z) + fderiv ℝ b z (v t z))) t

def LinearizedScalar (α : ℝ) (b : Field) (u : Point → Point) (w : Path) (v : Velocity) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry w) ∧ ContDiff ℝ ∞ (Function.uncurry v) ∧
  ∀ t : ℝ, Periodic (w t) ∧ Periodic (v t) ∧ mean (w t) = 0 ∧
    VelocityLaw α (w t) (v t) ∧ ∀ z : Point, HasDerivAt (fun s => w s z)
      (-(fderiv ℝ (w t) z (u z) + fderiv ℝ b z (v t z))) t

theorem Linearized.general {b : Field} {u : Point → Point} {w : Path} {v : Velocity}
    (H : Linearized α b u w v) : LinearizedScalar α b u w v :=
  ⟨H.1,H.2.1,fun t => ⟨(H.2.2 t).1,(H.2.2 t).2.1,(H.2.2 t).2.2.1,(H.2.2 t).2.2.2.2⟩⟩

theorem spectralIdentity.project (hs : spectralIdentity φ α L (δ*n) h F) (Y : ℝ) (a : ℂ) :
    h * (a * F Y).re = δ*n *
      (-shear φ α L Y * (a * (Complex.I*F Y)).re +
       densityDerivative φ L Y * (a * (Complex.I*profileMode α L (δ*n) F Y)).re) := by
  have he : (h:ℂ) * (a*F Y) = ((δ*n:ℝ):ℂ) *
      (-(shear φ α L Y:ℂ) * (a*(Complex.I*F Y)) +
       (densityDerivative φ L Y:ℂ) * (a*(Complex.I*profileMode α L (δ*n) F Y))) := by
    rw [mul_left_comm (h:ℂ),hs]
    ring
  simpa only [Complex.re_ofReal_mul,Complex.add_re,neg_mul,Complex.neg_re] using
    congrArg Complex.re he

theorem steady_gradient (hL : 10 < L) (hδ : 0 < δ) (hper : δ*L = 2*π)
    (he : ε ≤ 1/10) (p : Band.Bump ε φ) (α : ℝ) (z v : Point) :
    fderiv ℝ (steadyScalar φ α L δ) z v =
      δ^α * (-(densityDerivative φ L (z.2/δ)) * (v.2/δ)) := by
  let r := fun t : ℝ => z+t • v
  have hr : HasDerivAt r v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z
  have hd := ((steady_smooth (α:=α) hL hδ hper he p).1.differentiable
    (by simp) (r 0)).hasFDerivAt.comp_hasDerivAt 0 hr
  rw [show r 0 = z by simp [r]] at hd
  let Y := fun t : ℝ => (z.2+t*v.2)/δ
  have hY : HasDerivAt Y (v.2/δ) 0 := by
    simpa only [one_mul] using
      (((hasDerivAt_id' (0:ℝ)).mul_const v.2).const_add z.2).div_const δ
  have hb := ((background_deriv hL he p _).comp 0 hY).sub_const (centralMean φ L)
  rw [show Y 0 = z.2/δ by simp [Y]] at hb
  exact hd.unique (hb.const_mul (δ^α))

theorem stationary_linearized (ha : 1 < α) (hu : α < 2) (hL : 10 < L) (hδ : 0 < δ)
    (hper : δ * L = 2*π) (hn : n ≠ 0) (he : ε ≤ 1/10) (p : Band.Bump ε φ)
    (hp : Function.Periodic F L) (hF : ContDiff ℝ ∞ F)
    (hs : spectralIdentity φ α L (δ*n) h F) (z : Point) :
    h * angularWave α δ n F z +
    fderiv ℝ (angularWave α δ n F) z (steadyVelocity φ α L δ z) +
    fderiv ℝ (steadyScalar φ α L δ) z (velocity α (angularWave α δ n F) z) = 0 := by
  have hv : steadyVelocity φ α L δ z =
      (δ*shear φ α L (z.2/δ)) • ((1,0):Point) := by
    simp [steadyVelocity]
  rw [steady_gradient hL hδ hper he p,wave_vertical ha hu (by linarith) hδ hper hn hp hF,
    hv,map_smul,smul_eq_mul,angular_dx hδ hper α n hp hF,angular_eq hδ,
    mul_left_comm h,hs.project]
  field_simp
  ring

theorem growth_deriv (h t : ℝ) : HasDerivAt (growth h) (growth h t * h) t := by
  simpa only [growth,mul_assoc] using! ((hasDerivAt_const_mul (x:=t) h).exp).const_mul (-2)

theorem linearized_scalar_solution (ha : 1 < α) (hu : α < 2) (hL : 10 < L) (hδ : 0 < δ)
    (hper : δ * L = 2*π) (hn : n ≠ 0) (he : ε ≤ 1/10) (p : Band.Bump ε φ)
    (hp : Function.Periodic F L) (hF : ContDiff ℝ ∞ F)
    (hs : spectralIdentity φ α L (δ*n) h F) :
    LinearizedScalar α (steadyScalar φ α L δ) (steadyVelocity φ α L δ)
      (perturbation α δ h n F) (perturbationVelocity α δ h n F) := by
  have hc := angular_smooth hδ hper hp hF α n
  have hg : ContDiff ℝ ∞ (growth h) := by unfold growth; fun_prop
  have hu' := Synthesis.velocity_smooth hu.le hc
  refine ⟨(hg.comp contDiff_fst).smul (hc.1.comp contDiff_snd),
    (hg.comp contDiff_fst).smul (hu'.comp contDiff_snd),fun t => ?_⟩
  refine ⟨fun x k => congrArg (growth h t • ·) (hc.2 x k),
    fun x k => congrArg (growth h t • ·) (Synthesis.velocity_periodic α (angularWave α δ n F) x k),
    ?_,
    Rescale.velocity_smul (growth h t) (Synthesis.velocity_law hu.le hc),?_⟩
  · apply Complex.ofReal_injective
    rw [← FourierUnique.fourier_zero,perturbation,Rescale.fourier_smul,FourierUnique.fourier_zero,
      angular_mean_zero hδ α hn hF,Complex.ofReal_zero,mul_zero]
  intro z
  have hsm (c : ℝ) (M : Point →L[ℝ] ℝ) (v : Point) : (c • M) v = c * M v := rfl
  simp only [perturbation,perturbationVelocity,fderiv_const_smul_field,Pi.smul_apply,map_smul,
    hsm,smul_eq_mul]
  have h₀ := stationary_linearized ha hu hL hδ hper hn he p hp hF hs z
  convert (growth_deriv h t).mul_const (angularWave α δ n F z) using 1
  linear_combination -(growth h t) * h₀

theorem linearized_solution (ha : 1 < α) (hu : α < 2) (hL : 10 < L) (hδ : 0 < δ)
    (hper : δ * L = 2*π) (hn : n ≠ 0) (he : ε ≤ 1/10) (p : Band.Bump ε φ)
    (hp : Function.Periodic F L) (hF : ContDiff ℝ ∞ F) (hr : ∀ y, F (-y) = conj (F y))
    (hs : spectralIdentity φ α L (δ*n) h F) :
    Linearized α (steadyScalar φ α L δ) (steadyVelocity φ α L δ)
      (perturbation α δ h n F) (perturbationVelocity α δ h n F) := by
  have H := linearized_scalar_solution ha hu hL hδ hper hn he p hp hF hs
  refine ⟨H.1,H.2.1,fun t => ?_⟩
  obtain ⟨hw,hv,hm,hg⟩ := H.2.2 t
  exact ⟨hw,hv,hm,fun x => congrArg (growth h t • ·) (angular_even hδ α n hr x),hg⟩

end GsqgSingular.Riesz
