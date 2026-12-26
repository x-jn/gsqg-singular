/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/FourierDeriv.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0. -/
module

public import GsqgSingular.FourierUnique
public import GsqgSingular.Quotient
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
# Spatial differentiation in in:eq

The cell has side length 2π. A coordinate derivative therefore multiplies
the corresponding Fourier coefficient by i kⱼ, without a further scale factor.
In particular a C¹ velocity with the specified coefficients is divergence free.
-/
noncomputable section

open MeasureTheory Set GsqgSingular.FourierUnique
open scoped Real

namespace GsqgSingular.FourierDeriv

theorem character_endpoints (n : ℤ) : character n π = character n (-π) := by
  unfold character
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  exact ⟨-n, by push_cast; ring⟩

theorem character_deriv (n : ℤ) (x : ℝ) :
    HasDerivAt (character n) (character n x * (-Complex.I * n)) x := by
  have h : HasDerivAt (fun t : ℝ => -Complex.I * (n : ℂ) * t)
      (-Complex.I * n) x := by
    simpa only [mul_one, id_eq] using
      ((hasDerivAt_id (x : ℂ)).const_mul (-Complex.I * n)).comp_ofReal
  exact h.cexp

/-- Integrate the derivative of the product. No division by (n) is needed. -/
theorem integral_deriv {f g : ℝ → ℝ} (hg : Continuous g)
    (hd : ∀ x, HasDerivAt f (g x) x) (hp : Function.Periodic f (2 * π)) (n : ℤ) :
    (∫ x in Icc (-π) π, (g x : ℂ) * character n x) =
      Complex.I * n * ∫ x in Icc (-π) π, (f x : ℂ) * character n x := by
  let F := fun x => (f x : ℂ) * character n x
  let G := fun x => (g x : ℂ) * character n x
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hF : Continuous F := (Complex.continuous_ofReal.comp hf).mul (continuous_character n)
  have hG : Continuous G := (Complex.continuous_ofReal.comp hg).mul (continuous_character n)
  have hend : F π = F (-π) := by
    have he := hp (-π)
    rw [show -π + 2 * π = π by ring] at he
    simp only [F, character_endpoints, he]
  have hD (x : ℝ) : HasDerivAt F (G x - Complex.I * n * F x) x := by
    have h := (hd x).ofReal_comp.mul (character_deriv n x)
    convert h using 1
    unfold F G
    ring
  have hi : (∫ x in Icc (-π) π, G x - Complex.I * n * F x) = 0 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
      (neg_le_self Real.pi_pos.le), intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hD x) ((hG.sub (continuous_const.mul hF)).intervalIntegrable _ _),
      hend, sub_self]
  have hgF : IntegrableOn (fun x => Complex.I * n * F x) (Icc (-π) π) :=
    ((continuous_const (y := Complex.I * n)).mul hF).continuousOn.integrableOn_compact isCompact_Icc
  rw [integral_sub (hG.continuousOn.integrableOn_compact isCompact_Icc)
    hgF,
    integral_const_mul, sub_eq_zero] at hi
  exact hi

theorem derivative_continuous {f : Field} (hf : ContDiff ℝ 1 f) (e : Point) :
    Continuous (fun x => fderiv ℝ f x e) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem product_form (f : Field) (hf : Continuous f) (k : Mode) :
    Integrable (fun z : Point => (f z : ℂ) * Shift.phase k z)
      ((volume.restrict (Icc (-π) π)).prod (volume.restrict (Icc (-π) π))) := by
  have hi : IntegrableOn (fun z => (f z : ℂ) * Shift.phase k z) cell :=
    ((Complex.continuous_ofReal.comp hf).mul (Shift.continuous_phase _)).continuousOn.integrableOn_compact
      isCompact_Icc
  rw [IntegrableOn, cell, Icc_prod_eq, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  exact hi

private theorem normalized (f : Field) (k : Mode) :
    fourier f k = ((((2 * π) ^ 2)⁻¹ : ℝ) : ℂ) *
      ∫ z, (f z : ℂ) * Shift.phase k z ∂
        (volume.restrict (Icc (-π) π)).prod (volume.restrict (Icc (-π) π)) := by
  rw [fourier, cell, Icc_prod_eq, Measure.volume_eq_prod, ← Measure.prod_restrict, Complex.real_smul]
  rfl

theorem fourier_fst {f : Field} (hf : ContDiff ℝ 1 f) (hp : Periodic f) (k : Mode) :
    fourier (fun x => fderiv ℝ f x (1,0)) k = Complex.I * k.1 * fourier f k := by
  let g := fun z => fderiv ℝ f z (1, 0)
  have hg : Continuous g := derivative_continuous hf _
  obtain ⟨m,n⟩ := k
  rw [normalized, normalized, integral_prod_symm _ (product_form g hg _),
    integral_prod_symm _ (product_form f hf.continuous _), mul_left_comm (Complex.I * (m : ℂ))]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  have hd (x : ℝ) : HasDerivAt (fun r => f (r,y)) (g (x,y)) x :=
    ((hf.differentiable (by simp) (x,y)).hasFDerivAt).comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
  have hper : Function.Periodic (fun x => f (x,y)) (2 * π) := by
    intro x
    simpa [lattice, Prod.mk_add_mk] using hp (x,y) (1,0)
  have he := integral_deriv (hg.comp (continuous_id.prodMk (continuous_const (y := y)))) hd hper m
  simp_rw [phase_prod, ← mul_assoc, integral_mul_const]
  simp only [Function.comp_apply, id_eq] at he
  rw [he, mul_assoc (Complex.I * _)]

theorem fourier_snd {f : Field} (hf : ContDiff ℝ 1 f) (hp : Periodic f) (k : Mode) :
    fourier (fun x => fderiv ℝ f x (0,1)) k = Complex.I * k.2 * fourier f k := by
  let g := fun z => fderiv ℝ f z (0, 1)
  have hg : Continuous g := derivative_continuous hf _
  obtain ⟨m,n⟩ := k
  rw [normalized, normalized, integral_prod _ (product_form g hg _),
    integral_prod _ (product_form f hf.continuous _), mul_left_comm (Complex.I * (n : ℂ))]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have hd (y : ℝ) : HasDerivAt (fun r => f (x,r)) (g (x,y)) y :=
    ((hf.differentiable (by simp) (x,y)).hasFDerivAt).comp_hasDerivAt y
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
  have hper : Function.Periodic (fun y => f (x,y)) (2 * π) := by
    intro y
    simpa [lattice, Prod.mk_add_mk] using hp (x,y) (0,1)
  have he := integral_deriv (hg.comp ((continuous_const (y := x)).prodMk continuous_id)) hd hper n
  simp_rw [phase_prod, mul_comm (character m x), ← mul_assoc, integral_mul_const]
  simp only [Function.comp_apply, id_eq] at he
  rw [he, mul_assoc (Complex.I * _)]

theorem fourier_add {f g : Field} (hf : Continuous f) (hg : Continuous g) (k : Mode) :
    fourier (fun x => f x + g x) k = fourier f k + fourier g k := by
  rw [normalized, normalized, normalized]
  simp_rw [Complex.ofReal_add, add_mul]
  rw [integral_add (product_form _ hf k) (product_form _ hg k), mul_add]

/-- The two components of the physical velocity have zero mean. -/
theorem velocity_mean_zero {α : ℝ} {f : Field} {u : Point → Point} (hu : VelocityLaw α f u) :
    mean (fun x => (u x).1) = 0 ∧ mean (fun x => (u x).2) = 0 := by
  have h := hu 0
  simp only [FourierUnique.fourier_zero] at h
  simpa using h

def divergence (u : Point → Point) : Field := fun x =>
  fderiv ℝ (fun z => (u z).1) x (1,0) + fderiv ℝ (fun z => (u z).2) x (0,1)

theorem divergence_free {α : ℝ} {f : Field} {u : Point → Point}
    (hc : ContDiff ℝ 1 u) (hp : Periodic u) (hu : VelocityLaw α f u) :
    divergence u = 0 := by
  have h₁ : Periodic (fun x => (u x).1) := fun x k => congrArg Prod.fst (hp x k)
  have h₂ : Periodic (fun x => (u x).2) := fun x k => congrArg Prod.snd (hp x k)
  have d₁ := derivative_continuous hc.fst (1,0)
  have d₂ := derivative_continuous hc.snd (0,1)
  apply fourier_injective (d₁.add d₂) continuous_const _ (fun _ _ => rfl)
  · intro k
    change fourier (divergence u) k = fourier (0 : Field) k
    unfold divergence
    rw [fourier_add d₁ d₂, fourier_fst hc.fst h₁, fourier_snd hc.snd h₂,
      (hu k).1, (hu k).2, show fourier (0 : Field) k = 0 by simp [fourier]]
    ring
  · intro x k
    change divergence u (x + lattice k) = divergence u x
    unfold divergence
    rw [Quotient.periodic_fderiv h₁, Quotient.periodic_fderiv h₂]

/-- The incompressibility used for the flow in ou:local holds also on
the two time faces of a closed solution. -/
theorem solution_divergence_free {α S : ℝ} {f : Field} {θ : Path} {u : Velocity}
    (h : Solves α f S θ u) {t : ℝ} (ht : t ∈ Icc 0 S) :
    divergence (u t) = 0 := by
  refine divergence_free ?_ (h.velocityPeriodic t ht) (h.law t ht)
  exact (h.velocitySmooth.comp_contDiff
    ((contDiff_const (c := t)).prodMk contDiff_id) (fun _ => ⟨ht, trivial⟩)).of_le (by simp)

end GsqgSingular.FourierDeriv
