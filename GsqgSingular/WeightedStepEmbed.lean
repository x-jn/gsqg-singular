/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepPair
public import GsqgSingular.WeightedStepSource
public import GsqgSingular.WeightedStepConj
public import GsqgSingular.PropagatorEmbedding

@[expose] public section

/-!
# The energy component of a compatible vertical jet

The graph coefficient is measured in the two real copies simultaneously.
Its norm is bounded by the zeroth component alone. This last fact is
needed when the horizontal frequency is too large to charge derivatives
of the potential to the energy.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set MeasureTheory Propagator Hyperplane Horizontal Horizontal.VerticalJet
open Band (density Scales)
open scoped Real ComplexConjugate

variable {α ε R : ℝ} {φ : ℝ → ℝ} {M : ℕ}
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)

def energyMap (M : ℕ) : Jet (domain ε) M →L[ℝ] Pair (Graph (density φ)) :=
  (graphEquiv σ w.bump.profile).symm.toContinuousLinearMap.comp ((w.embed M).restrictScalars ℝ)

theorem sqrt_energyMap (z : Jet (domain ε) M) :
    √2 * ‖energyMap w σ M z‖ = ‖w.embed M z‖ := by
  change √2 * ‖(graphEquiv σ w.bump.profile).symm (w.embed M z)‖ = _
  rw [← graphEquiv_norm σ w.bump.profile,ContinuousLinearEquiv.apply_symm_apply]

theorem energyMap_bound (u : Jet (domain ε) M) :
    ‖energyMap w σ M u‖ ≤ ‖component (domain ε) M 0 u‖ := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < √2)
  rw [sqrt_energyMap]
  obtain ⟨Q,hQ⟩ := GraphKernel.signed_profileJet w.bump M
  have h := w.memLp_value u
  have hi := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  have hi' := (GraphKernel.signed_tau w.bump w.thin hi).1
  let B := ‖component (domain ε) M 0 u‖
  have hp : Integrable (fun y => ‖signedProfile φ y‖ * B^2) :=
    (profile_integrable hQ).norm.mul_const _
  change ‖w.embed M u‖ ≤ √2 * B
  rw [w.embed_norm,GraphKernel.tau,← Real.sqrt_sq (show 0 ≤ B from norm_nonneg _),
    ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∫ y, ‖signedProfile φ y‖ * B^2 := by
      refine integral_mono hi' hp ?_
      intro y
      dsimp only
      rw [mul_pow,Real.sq_sqrt (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (value_le _ _ _) 2) (norm_nonneg _)
    _ ≤ _ := by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (signedProfile_mass w.bump) (sq_nonneg _)

theorem value_bar {E : Set ℝ} [CompactSpace E] (j : ℕ) (u : Jet E M) (y : ℝ) :
    value j (barJet u) y = conj (value j u y) := by
  by_cases hy : y ∈ E
  · rw [value,value,Compactness.rep_of_mem _ hy,Compactness.rep_of_mem _ hy,component_barJet]
  · simp [value,Compactness.rep,hy]

theorem bar_energyMap (u : Jet (domain ε) M) :
    ‖energyMap w σ M (barJet u)‖ = ‖energyMap w σ M u‖ := by
  apply mul_left_cancel₀ (by positivity : √2 ≠ 0)
  rw [sqrt_energyMap,sqrt_energyMap,w.embed_norm,w.embed_norm]
  simp only [GraphKernel.tau,value_bar,Complex.norm_conj]

theorem energyMap_injective (M : ℕ) : Function.Injective (energyMap w σ M) :=
  (graphEquiv σ w.bump.profile).symm.injective.comp (w.embed_injective M)

end GsqgSingular.WeightedStep
