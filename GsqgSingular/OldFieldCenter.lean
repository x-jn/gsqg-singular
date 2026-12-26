/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldCoefficient
public import GsqgSingular.OldFieldBase
public import GsqgSingular.BandSmoothCenter

@[expose] public section

/-!
# The plateau coefficients in the original frozen notation

The horizontal integral is over the two original bands. Its complex
version is real at the centre by the symmetry of the selected mode.
-/

noncomputable section
open Set MeasureTheory
namespace GsqgSingular.OldField
open GraphLevel FirstProfile

variable {α e R f μ κ : ℝ} {φ : ℝ → ℝ} {u : ℝ → ℂ}

theorem weight_bands (ha : 1 < α) (hu : α < 2) (hf : 0 < f)
    (he : 0 < e) (he' : e ≤ 1/10) (hp : Band.Bump e φ)
    (h : Band.SmoothWave e φ (α-1) f μ u) :
    IntegrableOn (weight α f (signedDensity φ) u) (bands e) ∧
    β₁ α (harmonic f (signedDensity φ) u) =
      2*f^2 * (∫ y in bands e, weight α f (signedDensity φ) u y) ∧
    (∫ y in bands e, weight α f (signedDensity φ) u y) =
      (Band.potential (α-1) f (Band.scalarWave φ u) 0).re := by
  have A : Admissible e univ (signedDensity φ) 0 :=
    admissible_of_bump hp he he' contDiffOn_const (by intro w _; norm_num [Pi.zero_def])
  obtain ⟨B,_,hb⟩ := density_bounds hp he'
  obtain ⟨hi,hβ⟩ := wave_integral ha hu hf A (normalized hp he') (signedDensity_smooth hp) h hb
  have h₀ (y) (hy : y ∉ bands e) : weight α f (signedDensity φ) u y = 0 := by
    have hz : signedDensity φ y = 0 := by
      by_contra hne
      exact hy (supported A hne)
    rw [weight,hz,zero_mul,zero_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h₀]
  refine ⟨hi.integrableOn,hβ,?_⟩
  rw [weight_eq hf]
  have hi' := complex_integrable ha hu A h hb
  refine (show (∫ y, (GraphKernel.blockDensity α f 0 (fun w => (signedDensity φ w : ℂ)*u w) y).re) =
    (∫ y, GraphKernel.blockDensity α f 0 (fun w => (signedDensity φ w : ℂ)*u w) y).re
    from integral_re hi').trans ?_
  apply congrArg Complex.re
  unfold Band.potential Riesz.block
  refine integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
  change GraphKernel.blockDensity α f 0 (fun w => (signedDensity φ w : ℂ)*u w) y =
    Band.scalarWave φ u y * (Band.G (α-1) |f| |0-y| : ℂ)
  rw [GraphKernel.blockDensity,Band.scalarWave,(hp.b_deriv y).deriv,neg_sub,
    Complex.real_smul,signedDensity,mul_comm]

theorem frozen_coefficients (ha : 1 < α) (hu : α < 2) (hf : 0 < f) (hR : f ≤ R)
    (s : Band.Scales (α-1) R e) (hp : Band.Bump e φ)
    (h : Band.SmoothWave e φ (α-1) f μ u) (hk : 0 < κ)
    (hr : ∀ y ∈ Band.I e, κ ≤ (u y).re) :
    β₀ α (strip φ) = Band.beta (Band.density φ) (α-1) ∧
    β₁ α (harmonic f (signedDensity φ) u) = 2*f^2 * Band.centerMass φ (α-1) f u := by
  obtain ⟨_,he,he'⟩ := weight_bands ha hu hf s.pos s.thin hp h
  refine ⟨shear_frozen ha hu s hp,?_⟩
  rw [he,he',(h.center s hp hf hR hk hr).1,Complex.ofReal_re]

end GsqgSingular.OldField
end
