/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszSlicePotential

@[expose] public section

/-!
# Exponential solutions of the linearized PDE give block eigenvectors
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped ContDiff
namespace GsqgSingular.Riesz
open Synthesis (potential)
open FourierUnique (character)

variable {α δ L ε h : ℝ} {f : Field} {φ : ℝ → ℝ} {u : Point → Point}

def PhysicalEigen (α : ℝ) (b : Field) (u : Point → Point) (h : ℝ) (f : Field) : Prop :=
  ∃ w v, LinearizedScalar α b u w v ∧ w 0 = f ∧ ∀ t : ℝ, w t = exp (h*t) • f

def growingFields (α : ℝ) (b : Field) (u : Point → Point) : Set Field :=
  { f | ∃ h > 0, PhysicalEigen α b u h f }

def fieldSpan (α : ℝ) (b : Field) (u : Point → Point) :=
  Submodule.span ℝ (growingFields α b u)

def dx (f : Field) : Field := fun z => fderiv ℝ f z (1,0)

theorem PhysicalEigen.stationary {b : Field} (H : PhysicalEigen α b u h f) (hu : α < 2) :
    SmoothPeriodic f ∧ ∀ z : Point,
      h*f z + fderiv ℝ f z (u z) +
        fderiv ℝ b z (Synthesis.rotatedGradient (potential α f) z) = 0 := by
  obtain ⟨w,v,hg,rfl,ht⟩ := H
  obtain ⟨hp,hv,_,hl,he⟩ := hg.2.2 0
  have hf : SmoothPeriodic (w 0) :=
    ⟨hg.1.comp (contDiff_const.prodMk contDiff_id),hp⟩
  have hc : Continuous (v 0) := hg.2.1.continuous.comp
    (continuous_const.prodMk continuous_id)
  have hh := Synthesis.velocity_eq_rotatedGradient hu.le hf hc hv hl
  refine ⟨hf,fun z => ?_⟩
  have hd : HasDerivAt (fun t => w t z) (h*w 0 z) 0 := by
    have hu' : (fun t => w t z) = fun t => exp (h*t) * w 0 z :=
      funext fun t => congrFun (ht t) z
    rw [hu']
    simpa only [mul_zero,exp_zero,one_mul] using
      ((hasDerivAt_const_mul (x:=(0:ℝ)) h).exp.mul_const (w 0 z))
  have h₁ := hd.unique (he z)
  rw [← hh,h₁]
  ring

theorem PhysicalEigen.scaled (H : PhysicalEigen α (steadyScalar φ α L δ)
    (steadyVelocity φ α L δ) h f) (hu : α < 2) (hL : 10 < L) (hδ : 0 < δ)
    (hper : δ*L = 2*π) (he : ε ≤ 1/10) (p : Band.Bump ε φ) (x Y : ℝ) :
    δ*h * f (x,δ*Y) = densityDerivative φ L Y * δ^α * dx (potential α f) (x,δ*Y) -
      δ^2*shear φ α L Y * dx f (x,δ*Y) := by
  have hh := (H.stationary hu).2 (x,δ*Y)
  have he' : steadyVelocity φ α L δ (x,δ*Y) = (δ*shear φ α L Y) • ((1,0):Point) := by
    simp [steadyVelocity,mul_div_cancel_left₀ _ hδ.ne']
  rw [steady_gradient hL hδ hper he p,he',map_smul,smul_eq_mul] at hh
  simp only [Synthesis.rotatedGradient,mul_div_cancel_left₀ _ hδ.ne'] at hh
  unfold dx
  field_simp at hh
  linear_combination hh

theorem PhysicalEigen.relation (H : PhysicalEigen α (steadyScalar φ α L δ)
    (steadyVelocity φ α L δ) h f) (hu : α < 2) (hL : 10 < L) (hδ : 0 < δ)
    (hper : δ*L = 2*π) (he : ε ≤ 1/10) (p : Band.Bump ε φ) (n : ℤ) (Y : ℝ) :
    (δ:ℂ)*h * slice δ f n Y =
      (densityDerivative φ L Y:ℂ)*((δ^α:ℝ):ℂ) *
        (Complex.I*n*slice δ (potential α f) n Y) -
      (δ:ℂ)^2*shear φ α L Y * (Complex.I*n*slice δ f n Y) := by
  have hf := (H.stationary hu).1
  have hp := Synthesis.potential_regular hu.le hf
  have hi := slice_integrable (Decay.smooth_periodic_deriv hf (1,0)).1.continuous δ n Y
  have hj := slice_integrable (Decay.smooth_periodic_deriv hp (1,0)).1.continuous δ n Y
  rw [← slice_derivative hp,← slice_derivative hf,slice,slice,slice,
    ← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_sub (hj.const_mul _) (hi.const_mul _)]
  refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
  have hr := congrArg Complex.ofReal (H.scaled hu hL hδ hper he p x Y)
  simp only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_pow,dx] at hr
  linear_combination (character n x) * hr

theorem PhysicalEigen.zero_slice (H : PhysicalEigen α (steadyScalar φ α L δ)
    (steadyVelocity φ α L δ) h f) (hu : α < 2) (hL : 10 < L) (hδ : 0 < δ)
    (hper : δ*L = 2*π) (he : ε ≤ 1/10) (p : Band.Bump ε φ) (hh : 0 < h) :
    slice δ f 0 = 0 := by
  funext Y
  have h₀ := H.relation hu hL hδ hper he p 0 Y
  simp only [Int.cast_zero,mul_zero,zero_mul,sub_self] at h₀
  exact (mul_eq_zero.mp h₀).resolve_left (by
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hδ.ne') (Complex.ofReal_ne_zero.mpr hh.ne'))

theorem PhysicalEigen.spectral (H : PhysicalEigen α (steadyScalar φ α L δ)
    (steadyVelocity φ α L δ) h f) (ha : 1 < α) (hu : α < 2) (hL : 10 < L) (hδ : 0 < δ)
    (hper : δ*L = 2*π) (he : ε ≤ 1/10) (p : Band.Bump ε φ) {n : ℤ} (hn : n ≠ 0) :
    spectralIdentity φ α L (δ*n) h (slice δ f n) := by
  intro Y
  have h₁ := H.relation hu hL hδ hper he p n Y
  have h₂ := slice_potential ha hu (by linarith : 0 < L) hδ hper hn (H.stationary hu).1 Y
  rw [Complex.ofReal_pow] at h₂
  rw [Complex.ofReal_mul,Complex.ofReal_intCast]
  apply mul_left_cancel₀ (show (δ:ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr hδ.ne')
  linear_combination h₁ + (densityDerivative φ L Y:ℂ) * Complex.I * n * h₂

end GsqgSingular.Riesz
