/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepSeed
public import GsqgSingular.WeightedStepEmbed
public import GsqgSingular.PropagatorTerminal

@[expose] public section

/-!
# Uniform smooth traces for the first lattice

The regularity estimate is applied to both quadratures of the initial
point, not to the potential. Hence arbitrary orders can be used without
changing the size threshold on L or the space of sources.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set MeasureTheory Propagator Hyperplane Horizontal Horizontal.VerticalJet
open Band (density Scales)
open scoped Real

variable {α ε R : ℝ} {φ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)

theorem first_lift (M : ℕ) :
    ∃ K ≥ 1, ∀ {a f k h : ℝ} {U : Graph (density φ) →L[ℝ] Graph (density φ)}
      {Y : Graph (density φ)} {N : ℝ → FullGraph (density φ)},
      a ≤ 0 → 0 < f*k → Choice (density φ) (α-1) (f*k) h U Y →
      ∀ hN : IntervalIntegrable N volume a 0,
      ∃ x : Jet (domain ε) M, w.embed M x = firstSeed σ w.bump.profile f k U hN ∧
        ‖x‖ ≤ K * ‖w.embed M x‖ := by
  obtain ⟨K,hK,hreg⟩ := w.frozen_trace σ M
  refine ⟨2*K,by linarith,?_⟩
  intro a f k h U Y N ha hk hU hN
  by_cases hd : k ≤ 7/2
  · rw [firstSeed,ite_eq_left hd]
    obtain ⟨ζ,he⟩ := frozen_eigen σ w.bump.profile ha hk hU hN
    let g := firstInitial σ w.bump.profile f k U hN
    have hbound (d : Side) :
        ‖graphMap σ w.bump.profile (frozenPart σ w.bump.profile f k U d hN a)‖ ≤ ‖g‖ := by
      rw [graphMap_norm,← initial_part σ w.bump.profile d hN]
      refine (mul_le_mul_of_nonneg_left (d.le _) (Real.sqrt_nonneg _)).trans_eq ?_
      rw [← graphEquiv_norm σ w.bump.profile,ContinuousLinearEquiv.apply_symm_apply]
    obtain ⟨x,hx,h₁⟩ := hreg hk.ne' _ (he .first)
    obtain ⟨y,hy,h₂⟩ := hreg hk.ne' _ (he .second)
    have hg : w.embed M (x + Complex.I • y) = g := by
      rw [map_add,map_smul,hx,hy]
      rfl
    refine ⟨x + Complex.I • y,hg,?_⟩
    rw [hg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Complex.norm_I,one_mul]
    rw [hx] at h₁
    rw [hy] at h₂
    have hK₀ := zero_le_one.trans hK
    have h₁' := h₁.trans (mul_le_mul_of_nonneg_left (hbound .first) hK₀)
    have h₂' := h₂.trans (mul_le_mul_of_nonneg_left (hbound .second) hK₀)
    exact (add_le_add h₁' h₂').trans_eq (by ring)
  · exact ⟨0,by simp [firstSeed,hd],by simp⟩

end GsqgSingular.WeightedStep
