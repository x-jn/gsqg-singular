/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.Banach

@[expose] public section

/-!
# Fixed scale and radius

The ordinary analytic Fourier norm at fixed scale is the path norm for
the one-point parameter space and time weight one. Thus the complete
space and all coefficient estimates apply without a time variable.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.Horizontal.Weights
open VerticalJet

variable {ω ρ : ℝ} {E : Set ℝ} [CompactSpace E] {m : ℕ} {μ : Measure ℝ}

/-- A constant path of unit time weight. -/
def fixed (hω : 0 < ω) (hρ : 0 ≤ ρ) : Weights Unit where
  ω := ContinuousMap.const _ ω
  ρ := ContinuousMap.const _ ρ
  w := ContinuousMap.const _ 1
  ω_pos _ := hω
  ρ_nonneg _ := hρ
  w_pos _ := zero_lt_one

@[simp] theorem fixed_envelope (hω : 0 < ω) (hρ : 0 ≤ ρ) (k : ℝ)
    (u : C(Unit, Jet E m)) :
    (fixed hω hρ).envelope k u = Real.exp (ρ * |k|) * A ω k (u ()) := by
  rw [envelope_eq]
  simp [fixed]

theorem fixed_mass (hω : 0 < ω) (hρ : 0 ≤ ρ) (u : (fixed hω hρ).Space μ E m) :
    ‖u‖ = ∫ k, Real.exp (ρ * |k|) * A ω k (coeff u k ()) ∂μ := by
  rw [mass_eq_integral]
  simp [fixed]

/-- A coefficient with the stated integral finite defines an element of
the Banach space, preserving its representative almost everywhere. -/
theorem fixed_of_integrable (hω : 0 < ω) (hρ : 0 ≤ ρ)
    {f : ℝ → Jet E m} (hf : AEStronglyMeasurable f μ)
    (hi : Integrable (fun k => Real.exp (ρ * |k|) * A ω k (f k)) μ) :
    ∃ u : (fixed hω hρ).Space μ E m, (fun k => coeff u k ()) =ᵐ[μ] f ∧
      ‖u‖ = ∫ k, Real.exp (ρ * |k|) * A ω k (f k) ∂μ := by
  let F := fun k => ContinuousMap.const Unit (f k)
  have hc : Continuous (fun v : Jet E m => ContinuousMap.const Unit v) :=
    ContinuousMap.continuous_of_continuous_uncurry _ continuous_fst
  have hF : (fixed hω hρ).Finite μ F := by
    refine (finite_iff (hc.comp_aestronglyMeasurable hf)).mpr ?_
    simpa only [Function.comp_def, fixed_envelope, ContinuousMap.const_apply] using hi
  have he : (fun k => coeff hF.toSpace k ()) =ᵐ[μ] f := by
    filter_upwards [coeff_toSpace hF] with k hk
    rw [hk]
    rfl
  refine ⟨hF.toSpace, he, ?_⟩
  rw [fixed_mass]
  refine integral_congr_ae ?_
  filter_upwards [he] with k hk
  rw [hk]

end GsqgSingular.Horizontal.Weights
