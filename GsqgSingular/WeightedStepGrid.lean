/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepSplice
public import GsqgSingular.WeightedStepTraits

@[expose] public section

/-!
# A bounded operator between the actual lattice path spaces

Each fixed grid, radius and pair of clocks gives a bounded operator,
including the zero projection at frequency zero. Its coefficients are
the same as those of the uniform weighted theorem.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000

namespace GsqgSingular.WeightedStep

open Set MeasureTheory Propagator Hyperplane Horizontal.VerticalJet
open Band (Scales density)
open Horizontal (Weights)
open Horizontal.Capped (Grid Space coeff)
open scoped ENNReal

variable {α ε R s u δ L f D : ℝ} {φ : ℝ → ℝ} {M : ℕ}

def commonCLM (hs : s ≤ 0) (u : ℝ) :
    Course ε M s →L[ℂ] Course ε M u :=
  LinearMap.mkContinuous
    { toFun := common u
      map_add' := fun X Y => by
        have h := common_sub u (X+Y) Y
        rw [add_sub_cancel_right] at h
        exact sub_eq_iff_eq_add.mp h.symm
      map_smul' := fun z X => by
        refine ContinuousMap.ext fun t => ?_
        rw [common_apply,extend_smul]; rfl }
    1 (fun X => by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t => ?_
      change ‖common u X t‖ ≤ ‖X‖
      rw [common_apply,extend_on _ (show max s t.val ∈ Icc s 0 from
        ⟨le_max_left _ _,max_le hs t.property.2⟩)]
      exact X.norm_coe_le_norm _)

variable [IsProbabilityMeasure (density φ)]
    {w : StripProfile α ε φ} {σ : Scales (α-1) R ε}
    {S : Schedule s 0 δ} {U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)}
    {Y : ℝ → Graph (density φ)} {F : Family ε M s}
    (h : SelectedAt w σ S U Y L f D F) (hs : s ≤ 0)
    (G : Grid) (K : ℝ) (J H : ℝ≥0∞)
    (V : Weights (Icc s (0:ℝ))) (W : Weights (Icc u (0:ℝ)))

def SelectedAt.gridCLM :
    Space G J V (domain ε) M →L[ℂ] Space G H W (domain ε) M :=
  splice G K J H V W (fun j => (commonCLM hs u).comp (h.toCLM hs (G.freq j)))

theorem SelectedAt.gridCLM_coeff (N : Space G J V (domain ε) M) (j : ℤ) :
    coeff (h.gridCLM hs G K J H V W N) j = latticePath G K F (coeff N) u j := by
  rw [SelectedAt.gridCLM,splice_coeff,latticePath]
  by_cases hj : j ∈ labels G K
  · rw [indicator_of_mem hj,projected_in _ _ _ _ hj]
    rfl
  · rw [indicator_of_notMem hj,projected_out _ _ _ _ hj,common_zero]

end GsqgSingular.WeightedStep

