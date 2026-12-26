/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszLinearPotential

@[expose] public section

/-!
# Physical vertical velocity and its horizontal derivative

All differentiations are in the angular variables of the original torus.
-/

noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace GsqgSingular.Riesz
open GraphKernel (phase)
open Synthesis (velocity)

variable {α δ L : ℝ} {F : ℝ → ℂ} {n : ℤ}

theorem angular_even (hδ : 0 < δ) (α : ℝ) (n : ℤ)
    (he : ∀ y, F (-y) = conj (F y)) : Function.Even (angularWave α δ n F) := by
  intro x
  simp only [angular_eq hδ,Prod.fst_neg,Prod.snd_neg,neg_div,mul_neg,GraphKernel.phase_neg,
    he,← map_mul,Complex.conj_re]

theorem angular_mean_zero (hδ : 0 < δ) (α : ℝ) (hn : n ≠ 0) (hF : ContDiff ℝ ∞ F) :
    mean (angularWave α δ n F) = 0 := by
  let g := fun z : Point => phase (n*z.1) * F (z.2/δ)
  have hc : Continuous g := (Synthesis.character_smooth.continuous.comp
    (continuous_const.mul continuous_fst)).mul (hF.continuous.comp (continuous_snd.div_const δ))
  have hx : (∫ x in Icc (-π) π, phase (n*x)) = 0 := by
    have he (x : ℝ) : phase (n*x) = FourierUnique.character (-n) x := by
      rw [phase,FourierUnique.character]
      congr 1
      push_cast
      ring
    simp_rw [he]
    exact Shift.integral_phase_coord (neg_ne_zero.mpr hn)
  have he : (∫ z in cell, g z) = 0 := by
    rw [cell,Icc_prod_eq,Measure.volume_eq_prod,
      setIntegral_prod_mul (fun x => phase (n*x)) (fun y => F (y/δ)),hx,zero_mul]
  have hi : IntegrableOn g cell := hc.continuousOn.integrableOn_compact isCompact_Icc
  have hr : (∫ z in cell, (g z).re) = (∫ z in cell, g z).re := integral_re hi
  rw [mean,show angularWave α δ n F = fun z => δ^α * (g z).re from
    funext (angular_eq hδ _ _ _),integral_const_mul,hr,he]
  simp

theorem harmonic_deriv (n : ℤ) (x : ℝ) (b : ℂ) :
    HasDerivAt (fun t : ℝ => (phase (n*t) * b).re)
      ((n:ℝ) * (phase (n*x) * (Complex.I*b)).re) x := by
  have h : HasDerivAt (fun t : ℝ => (n:ℝ)*t) n x := hasDerivAt_const_mul _
  have hφ := (Synthesis.character_deriv _).scomp x h
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hφ.mul_const b)
  simpa only [smul_mul_assoc,mul_assoc,Complex.real_smul,Complex.reCLM_apply,Complex.re_ofReal_mul,
    Function.comp_def,phase,Synthesis.character] using hr

theorem horizontal_derivative {A : ℝ} {b : ℂ} {g : Field} (z : Point)
    (hc : DifferentiableAt ℝ g z) (n : ℤ)
    (he : ∀ x, g (x,z.2) = A * (phase (n*x)*b).re) :
    fderiv ℝ g z (1,0) = A * (n * (phase (n*z.1)*(Complex.I*b)).re) := by
  let r := fun x : ℝ => (x,z.2)
  have hr : HasDerivAt r ((1,0):Point) z.1 :=
    (hasDerivAt_id' z.1).prodMk (hasDerivAt_const _ _)
  have h := hc.hasFDerivAt.comp_hasDerivAt z.1 hr
  rw [show g ∘ r = fun x => A * (phase (n*x)*b).re from funext he] at h
  exact h.unique ((harmonic_deriv n z.1 b).const_mul A)

theorem angular_dx (hδ : 0 < δ) (hper : δ*L = 2*π) (α : ℝ) (n : ℤ)
    (hp : Function.Periodic F L) (hF : ContDiff ℝ ∞ F) (z : Point) :
    fderiv ℝ (angularWave α δ n F) z (1,0) =
      δ^α * (n * (phase (n*z.1)*(Complex.I * F (z.2/δ))).re) :=
  horizontal_derivative z ((angular_smooth hδ hper hp hF α n).1.differentiable (by simp) z)
    n (fun _ => angular_eq hδ _ _ _ _)

theorem wave_vertical (ha : 1 < α) (hu : α < 2) (hL : 0 < L) (hδ : 0 < δ)
    (hper : δ * L = 2*π) (hn : n ≠ 0)
    (hp : Function.Periodic F L) (hF : ContDiff ℝ ∞ F) (z : Point) :
    (velocity α (angularWave α δ n F) z).2 =
      δ^2 * (n * (phase (n*z.1) * (Complex.I * profileMode α L (δ*n) F (z.2/δ))).re) := by
  have hs := angular_smooth hδ hper hp hF α n
  rw [Synthesis.velocity_as_potential hu.le hs,Synthesis.rotatedGradient]
  exact horizontal_derivative z
    ((Synthesis.potential_regular hu.le hs).1.differentiable (by simp) z)
    n (fun _ => wave_potential ha hu hL hδ hper hn hp hF _)

theorem wave_lower_left (ha : 1 < α) (hu : α < 2) (hL : 0 < L) (hδ : 0 < δ)
    (hper : δ * L = 2*π) (hn : n ≠ 0)
    (hp : Function.Periodic F L) (hF : ContDiff ℝ ∞ F) :
    (fderiv ℝ (velocity α (angularWave α δ n F)) 0 (1,0)).2 =
      -((δ*n)^2) * (profileMode α L (δ*n) F 0).re := by
  let v := velocity α (angularWave α δ n F)
  have hs : DifferentiableAt ℝ v 0 :=
    (Synthesis.velocity_smooth hu.le (angular_smooth hδ hper hp hF _ _)).differentiable (by simp) _
  have h := horizontal_derivative (0:Point) hs.snd n (A:=δ^2*n)
    (b:=Complex.I * profileMode α L (δ*n) F 0) (fun x => by
      simp only [v,wave_vertical ha hu hL hδ hper hn hp hF,Prod.snd_zero,zero_div,mul_assoc])
  rw [hs.hasFDerivAt.snd.fderiv] at h
  simp [phase,pow_two,← mul_assoc,Complex.I_mul_I,v] at h
  rw [h]
  ring

end GsqgSingular.Riesz
