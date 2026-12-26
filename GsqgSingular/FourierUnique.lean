/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/FourierUnique.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0. -/
module

public import GsqgSingular.Shift
public import Mathlib.Analysis.Fourier.AddCircle

@[expose] public section

/-!
# Uniqueness of the velocity specified in in:eq

A real continuous periodic field is determined by the coefficients in
`GsqgSingular.fourier`. We apply one-dimensional Fourier uniqueness to an integrated
slice and then to each vertical slice. The only series summed in this
argument has identically zero coefficients.
-/
noncomputable section

open MeasureTheory Set
open scoped Real

namespace GsqgSingular.FourierUnique

/-- Angular characters on the real lift, with the negative sign of the transform. -/
def character (n : ℤ) (x : ℝ) : ℂ := Complex.exp ((-Complex.I * n) * x)

theorem continuous_character (n : ℤ) : Continuous (character n) := by
  unfold character
  fun_prop

theorem character_eq (n : ℤ) (x : ℝ) :
    AddCircle.fourier (-n) (x : AddCircle (2 * π)) = character n x := by
  rw [AddCircle.fourier_coe_apply, character]
  congr 1
  apply (div_eq_iff (Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne')).mpr
  push_cast
  ring

theorem phase_prod (m n : ℤ) (x y : ℝ) :
    Shift.phase (m,n) (x,y) = character m x * character n y := by
  rw [Shift.phase, character, character, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem unique_one {f : ℝ → ℂ} (hf : Continuous f) (hp : Function.Periodic f (2 * π))
    (hz : ∀ n : ℤ, ∫ x in Icc (-π) π, character n x * f x = 0) (x : ℝ) :
    f x = 0 := by
  let : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  let F : C(AddCircle (2 * π), ℂ) := ⟨hp.lift, continuous_coinduced_dom.mpr hf⟩
  have hF (t : ℝ) : F (t : AddCircle (2 * π)) = f t := rfl
  have he (n : ℤ) : AddCircle.fourierCoeff F n = 0 := by
    rw [AddCircle.fourierCoeff_eq_intervalIntegral F n (-π),
      show -π + 2 * π = π by ring,
      intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le),
      ← integral_Icc_eq_integral_Ioc]
    simp_rw [character_eq, hF, smul_eq_mul, hz, smul_zero]
  have hs : Summable (AddCircle.fourierCoeff F) := by
    rw [show AddCircle.fourierCoeff F = fun _ : ℤ => (0 : ℂ) from funext he]
    exact summable_zero
  have hh := (AddCircle.hasSum_fourier_series_apply_of_summable hs
    (x : AddCircle (2 * π))).tsum_eq.symm
  simpa only [he, zero_smul, tsum_zero, hF] using hh

/-- Fubini step for each vertical frequency, on the closed fundamental cell. -/
theorem factorization {f : Point → ℂ} (hf : Continuous f) (m n : ℤ) :
    (∫ z in cell, f z * Shift.phase (m,n) z) =
      ∫ x in Icc (-π) π, character m x *
        ∫ y in Icc (-π) π, character n y * f (x,y) := by
  have hi : IntegrableOn (fun z => f z * Shift.phase (m,n) z) cell :=
    (hf.mul (Shift.continuous_phase _)).continuousOn.integrableOn_compact isCompact_Icc
  rw [cell, Icc_prod_eq, Measure.volume_eq_prod] at hi ⊢
  rw [setIntegral_prod _ hi]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x _
  dsimp only
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro y _
  dsimp only
  rw [phase_prod]
  ring

theorem unique_two {f : Point → ℂ} (hf : Continuous f) (hp : Periodic f)
    (hz : ∀ k, ∫ z in cell, f z * Shift.phase k z = 0) (z : Point) : f z = 0 := by
  have h₁ (x y : ℝ) : f (x + 2 * π, y) = f (x, y) := by
    simpa [lattice, Prod.mk_add_mk] using hp (x,y) (1,0)
  have h₂ (x y : ℝ) : f (x, y + 2 * π) = f (x, y) := by
    simpa [lattice, Prod.mk_add_mk] using hp (x,y) (0,1)
  obtain ⟨a, b⟩ := z
  refine unique_one (f := fun y => f (a,y)) (hf.comp (continuous_const.prodMk continuous_id))
    (h₂ a) ?_ b
  intro n
  refine unique_one (f := fun x => ∫ y in Icc (-π) π, character n y * f (x,y)) ?_ ?_ ?_ a
  · apply continuous_parametric_integral_of_continuous
      (f := fun x y => character n y * f (x,y)) _ isCompact_Icc
    exact ((continuous_character n).comp continuous_snd).mul hf
  · intro x
    simp only [h₁]
  · intro m
    rw [← factorization hf, hz]

/-- The definition at zero frequency is the normalized real mean. -/
theorem fourier_zero (f : Field) : fourier f 0 = (mean f : ℂ) := by
  simp [fourier, mean, Complex.real_smul, integral_complex_ofReal]

/-- Injectivity applies to continuous fields before taking any derivative. -/
theorem fourier_injective {f g : Field}
    (hf : Continuous f) (hg : Continuous g) (pf : Periodic f) (pg : Periodic g)
    (he : ∀ k, fourier f k = fourier g k) : f = g := by
  let d := fun z => (f z : ℂ) - (g z : ℂ)
  have hd : Continuous d := (Complex.continuous_ofReal.comp hf).sub
    (Complex.continuous_ofReal.comp hg)
  have pd : Periodic d := by intro x k; simp only [d, pf x k, pg x k]
  have hz (k : Mode) : ∫ z in cell, d z * Shift.phase k z = 0 := by
    have h₁ : IntegrableOn (fun z => (f z : ℂ) * Shift.phase k z) cell :=
      ((Complex.continuous_ofReal.comp hf).mul (Shift.continuous_phase k)).continuousOn.integrableOn_compact
        isCompact_Icc
    have h₂ : IntegrableOn (fun z => (g z : ℂ) * Shift.phase k z) cell :=
      ((Complex.continuous_ofReal.comp hg).mul (Shift.continuous_phase k)).continuousOn.integrableOn_compact
        isCompact_Icc
    simp only [d, sub_mul]
    rw [integral_sub h₁ h₂, sub_eq_zero]
    exact (smul_right_injective ℂ (inv_ne_zero (pow_ne_zero 2 Real.two_pi_pos.ne'))) (he k)
  funext z
  exact Complex.ofReal_injective (sub_eq_zero.mp (unique_two hd pd hz z))

/-- Velocity is single valued for every continuous periodic pair satisfying
the coefficient relation, including when the scalar has nonzero mean. -/
theorem velocity_unique {α : ℝ} {f : Field} {u v : Point → Point}
    (hu : Continuous u) (hv : Continuous v) (pu : Periodic u) (pv : Periodic v)
    (lu : VelocityLaw α f u) (lv : VelocityLaw α f v) : u = v := by
  have h₁ : (fun x => (u x).1) = fun x => (v x).1 :=
    fourier_injective hu.fst hv.fst
      (fun x k => congrArg Prod.fst (pu x k)) (fun x k => congrArg Prod.fst (pv x k))
      (fun k => (lu k).1.trans (lv k).1.symm)
  have h₂ : (fun x => (u x).2) = fun x => (v x).2 :=
    fourier_injective hu.snd hv.snd
      (fun x k => congrArg Prod.snd (pu x k)) (fun x k => congrArg Prod.snd (pv x k))
      (fun k => (lu k).2.trans (lv k).2.symm)
  exact funext fun x => Prod.ext (congrFun h₁ x) (congrFun h₂ x)

theorem velocity_slice_unique {α S T : ℝ} {f g : Field} {θ ψ : Path} {u v : Velocity}
    (h : Solves α f S θ u) (h' : Solves α g T ψ v)
    {t : ℝ} (ht : t ∈ Icc 0 S) (ht' : t ∈ Icc 0 T) (he : θ t = ψ t) :
    u t = v t := by
  have hc : Continuous (fun x : Point => (t,x)) := continuous_const.prodMk continuous_id
  exact velocity_unique
    (h.velocitySmooth.continuousOn.comp_continuous hc (fun x => ⟨ht, mem_univ x⟩))
    (h'.velocitySmooth.continuousOn.comp_continuous hc (fun x => ⟨ht', mem_univ x⟩))
    (h.velocityPeriodic t ht) (h'.velocityPeriodic t ht') (h.law t ht)
    (he.symm ▸ h'.law t ht')

end GsqgSingular.FourierUnique
