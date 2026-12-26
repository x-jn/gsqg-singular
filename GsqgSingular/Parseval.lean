/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/Parseval.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0. -/
module

public import GsqgSingular.Decay
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

/-!
# The L² normalization in ou:local

A two-dimensional Parseval identity for the coefficients defined in
`GsqgSingular.Spec`. The proof uses one-dimensional Parseval twice. In between the
uses, the convergent sums of squared moduli supply their own integrable
majorant on the other interval. No derivative or rapid decay is necessary.
-/
noncomputable section

open MeasureTheory Set GsqgSingular.FourierUnique
open scoped Real

namespace GsqgSingular.Parseval

def coefficient (f : ℝ → ℂ) (n : ℤ) : ℂ :=
  (2 * π)⁻¹ • ∫ x in Icc (-π) π, character n x * f x

theorem line {f : ℝ → ℂ} (hf : Continuous f) :
    HasSum (fun n : ℤ => ‖coefficient f n‖ ^ 2)
      ((2 * π)⁻¹ * ∫ x in Icc (-π) π, ‖f x‖ ^ 2) := by
  have hp : -π < π := neg_lt_self Real.pi_pos
  have hm : MemLp f 2 (volume.restrict (Ioc (-π) π)) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
      (((hf.norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_Icc (a := -π) (b := π))).mono_set Ioc_subset_Icc_self)
  have he (n : ℤ) : AddCircle.fourierCoeffOn hp f n = coefficient f n := by
    rw [AddCircle.fourierCoeffOn_eq_integral, show π - -π = 2 * π by ring,
      intervalIntegral.integral_of_le hp.le, ← integral_Icc_eq_integral_Ioc]
    simp only [coefficient, one_div, character_eq, smul_eq_mul]
  have H := AddCircle.hasSum_sq_fourierCoeffOn hp hm
  simpa only [he, show π - -π = 2 * π by ring, intervalIntegral.integral_of_le hp.le,
    ← integral_Icc_eq_integral_Ioc, smul_eq_mul] using H

def partialCoeff (f : Field) (n : ℤ) (x : ℝ) :=
  coefficient (fun y => (f (x, y) : ℂ)) n

theorem continuous_partial {f : Field} (hf : Continuous f) (n : ℤ) :
    Continuous (partialCoeff f n) := by
  refine (continuous_parametric_integral_of_continuous (μ := volume) (s := Icc (-π) π)
    (f := fun x y => character n y * (f (x,y) : ℂ))
    ?_ isCompact_Icc).const_smul (2 * π)⁻¹
  exact ((continuous_character n).comp continuous_snd).mul (Complex.continuous_ofReal.comp hf)

theorem coefficient_twice {f : Field} (hf : Continuous f) (m n : ℤ) :
    fourier f (m,n) = coefficient (partialCoeff f n) m := by
  change ((2 * π) ^ 2)⁻¹ • (∫ z in cell, (f z : ℂ) * Shift.phase (m,n) z) = _
  have hfc : Continuous (fun z => (f z : ℂ)) := Complex.continuous_ofReal.comp hf
  rw [factorization hfc]
  unfold partialCoeff coefficient
  simp_rw [mul_smul_comm, integral_smul, smul_smul, ← pow_two, inv_pow]

/-- Sum the squared L² norms of the partial transforms. -/
theorem vertical {f : Field} (hf : Continuous f) :
    HasSum (fun n : ℤ => ∫ x in Icc (-π) π, ‖partialCoeff f n x‖ ^ 2)
      ((2 * π)⁻¹ * ∫ x in cell, f x ^ 2) := by
  let F := fun n x => ‖partialCoeff f n x‖ ^ 2
  let H := fun x => (2 * π)⁻¹ * ∫ y in Icc (-π) π, f (x,y) ^ 2
  have hF (n : ℤ) : Continuous (F n) := (continuous_partial hf n).norm.pow 2
  have hH : Continuous H := by
    refine continuous_const.mul (continuous_parametric_integral_of_continuous
      (μ := volume) (s := Icc (-π) π) (f := fun x y => f (x,y) ^ 2) ?_ isCompact_Icc)
    exact hf.pow 2
  have heach (x : ℝ) : HasSum (fun n => F n x) (H x) := by
    have hfc : Continuous (fun y => (f (x,y) : ℂ)) :=
      Complex.continuous_ofReal.comp (hf.comp (continuous_const.prodMk continuous_id))
    simpa only [F, H, partialCoeff, Complex.norm_real, Real.norm_eq_abs, sq_abs] using line hfc
  have hi : IntegrableOn (fun z => f z ^ 2) cell :=
    (hf.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  rw [cell, Icc_prod_eq, Measure.volume_eq_prod] at hi ⊢
  rw [setIntegral_prod _ hi, ← integral_const_mul]
  apply hasSum_integral_of_dominated_convergence (F := F) (f := H) F
    (fun i => (hF i).aestronglyMeasurable) _ _ _ (ae_of_all _ heach)
  · exact fun n => ae_of_all _ fun x => (Real.norm_of_nonneg (show 0 ≤ F n x from sq_nonneg _)).le
  · exact ae_of_all _ fun x => (heach x).summable
  · simp_rw [fun x => (heach x).tsum_eq]
    exact hH.continuousOn.integrableOn_compact isCompact_Icc

theorem parseval {f : Field} (hf : Continuous f) :
    HasSum (fun k : Mode => ‖fourier f k‖ ^ 2) (((2 * π) ^ 2)⁻¹ * ∫ x in cell, f x ^ 2) := by
  have h (n : ℤ) : HasSum (fun m : ℤ => ‖fourier f (m,n)‖ ^ 2)
      ((2 * π)⁻¹ * ∫ x in Icc (-π) π, ‖partialCoeff f n x‖ ^ 2) := by
    simp_rw [coefficient_twice hf]
    exact line (continuous_partial hf n)
  have h₂ : HasSum (fun n : ℤ => ∑' m : ℤ, ‖fourier f (m,n)‖ ^ 2)
      (((2 * π) ^ 2)⁻¹ * ∫ x in cell, f x ^ 2) := by
    simp_rw [fun n => (h n).tsum_eq]
    rw [← inv_pow, pow_two (2 * π)⁻¹, mul_assoc]
    exact (vertical hf).mul_left _
  let e := Equiv.prodComm ℤ ℤ
  apply (e.hasSum_iff).mp
  have hs : Summable (fun p : Mode => ‖fourier f (p.2,p.1)‖ ^ 2) :=
    (summable_prod_of_nonneg (fun p => sq_nonneg _)).mpr
      ⟨fun n => (h n).summable, h₂.summable⟩
  rw [← h₂.tsum_eq, ← hs.tsum_prod]
  exact hs.hasSum

/-- Unnormalized physical energy on the cell, with the Euclidean norm of
the velocity. This is the multiplier estimate used in ou:local and ou:first. -/
theorem velocity_contraction {α : ℝ} {f : Field} {u : Point → Point}
    (hα : α ≤ 1) (hf : Continuous f) (hu : Continuous u) (hfu : VelocityLaw α f u) :
    (∫ z in cell, (u z).1 ^ 2 + (u z).2 ^ 2) ≤ ∫ z in cell, f z ^ 2 := by
  have h₁ : Continuous (fun z => (u z).1) := hu.fst
  have h₂ : Continuous (fun z => (u z).2) := hu.snd
  have hi₁ : IntegrableOn (fun z => (u z).1 ^ 2) cell :=
    (h₁.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hi₂ : IntegrableOn (fun z => (u z).2 ^ 2) cell :=
    (h₂.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  rw [integral_add hi₁ hi₂]
  have h := hasSum_le (Decay.velocity_energy hα hfu)
    ((parseval h₁).add (parseval h₂)) (parseval hf)
  rw [← mul_add] at h
  exact le_of_mul_le_mul_left h (by positivity)

theorem fourier_sub {f g : Field} (hf : Continuous f) (hg : Continuous g) (k : Mode) :
    fourier (fun x => f x - g x) k = fourier f k - fourier g k := by
  have hc : Continuous (fun x => f x - g x) := hf.sub hg
  rw [eq_sub_iff_add_eq, ← FourierDeriv.fourier_add hc hg]
  simp only [sub_add_cancel]

theorem velocityLaw_sub {α : ℝ} {f g : Field} {u v : Point → Point}
    (hf : Continuous f) (hg : Continuous g) (hu : Continuous u) (hv : Continuous v)
    (hfu : VelocityLaw α f u) (hgv : VelocityLaw α g v) :
    VelocityLaw α (fun z => f z - g z) (fun z => u z - v z) := by
  intro k
  simp only [Prod.fst_sub, Prod.snd_sub, fourier_sub hf hg, fourier_sub hu.fst hv.fst,
    fourier_sub hu.snd hv.snd, (hfu k).1, (hfu k).2, (hgv k).1, (hgv k).2, mul_sub, and_self]

/-- The velocity difference in the L² estimate for uniqueness. -/
theorem velocity_difference {α : ℝ} {f g : Field} {u v : Point → Point}
    (hα : α ≤ 1) (hf : Continuous f) (hg : Continuous g) (hu : Continuous u) (hv : Continuous v)
    (hfu : VelocityLaw α f u) (hgv : VelocityLaw α g v) :
    (∫ z in cell, ((u z).1 - (v z).1)^2 + ((u z).2 - (v z).2)^2) ≤
      ∫ z in cell, (f z - g z)^2 := by
  have hs : Continuous (fun z => f z - g z) := hf.sub hg
  have ht : Continuous (fun z => u z - v z) := hu.sub hv
  simpa only [Prod.fst_sub, Prod.snd_sub] using
    velocity_contraction hα hs ht (velocityLaw_sub hf hg hu hv hfu hgv)

private theorem scalar (f : Field) (a : ℝ) (k : Mode) :
    fourier (fun z => a * f z) k = (a : ℂ) * fourier f k := by
  simp only [fourier, Complex.ofReal_mul, mul_assoc, integral_const_mul, mul_smul_comm]

/-- Spatial differentiation in a fixed real direction on the torus lift. -/
theorem directional {f : Field} (hf : ContDiff ℝ 1 f) (hp : Periodic f) (v : Point) (k : Mode) :
    fourier (fun z => fderiv ℝ f z v) k =
      (Complex.I * ((v.1 : ℂ) * k.1 + (v.2 : ℂ) * k.2)) * fourier f k := by
  have hlin : (fun z => fderiv ℝ f z v) = fun z =>
      v.1 * fderiv ℝ f z (1,0) + v.2 * fderiv ℝ f z (0,1) := by
    funext z
    have h : v.1 • ((1,0) : Point) + v.2 • ((0,1) : Point) = v := by
      ext <;> simp
    exact (congrArg (fderiv ℝ f z) h).symm.trans (by rw [map_add, map_smul, map_smul]; rfl)
  have h₁ : Continuous (fun z => v.1 * fderiv ℝ f z (1,0)) :=
    continuous_const.mul (FourierDeriv.derivative_continuous hf _)
  have h₂ : Continuous (fun z => v.2 * fderiv ℝ f z (0,1)) :=
    continuous_const.mul (FourierDeriv.derivative_continuous hf _)
  rw [hlin, FourierDeriv.fourier_add h₁ h₂, scalar, scalar,
    FourierDeriv.fourier_fst hf hp, FourierDeriv.fourier_snd hf hp]
  ring

/-- The differentiated velocity is the velocity of the differentiated
scalar, as used immediately after (ou:moser). -/
theorem velocity_derivative {α : ℝ} {f : Field} {u : Point → Point}
    (hf : ContDiff ℝ 1 f) (pf : Periodic f) (hu : ContDiff ℝ 1 u) (pu : Periodic u)
    (hfu : VelocityLaw α f u) (v : Point) :
    VelocityLaw α (fun z => fderiv ℝ f z v) (fun z => fderiv ℝ u z v) := by
  have h₁ : Periodic (fun x => (u x).1) := fun x k => congrArg Prod.fst (pu x k)
  have h₂ : Periodic (fun x => (u x).2) := fun x k => congrArg Prod.snd (pu x k)
  have e₁ : (fun z => (fderiv ℝ u z v).1) =
      fun z => fderiv ℝ (fun x => (u x).1) z v := by
    funext z
    rw [fderiv.fst (hu.differentiable (by simp) z)]
    rfl
  have e₂ : (fun z => (fderiv ℝ u z v).2) =
      fun z => fderiv ℝ (fun x => (u x).2) z v := by
    funext z
    rw [fderiv.snd (hu.differentiable (by simp) z)]
    rfl
  intro k
  rw [e₁, e₂, directional hu.fst h₁, directional hu.snd h₂, directional hf pf,
    (hfu k).1, (hfu k).2]
  constructor <;> ring

end GsqgSingular.Parseval
