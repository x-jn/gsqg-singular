/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.LatticeInput
public import GsqgSingular.Horizontal.LatticeSynthesis

@[expose] public section

/-!
# Time restriction and reparametrization on the capped lattice

Pulling back the three weights with the paths preserves all factors at
the sampled times. The operator is contractive for every continuous map.
-/

noncomputable section
open Set
open scoped ENNReal
namespace GsqgSingular.GraphLevel.Lattice
open Horizontal Horizontal.Capped Horizontal.VerticalJet

variable {T R : Type*} [TopologicalSpace T] [TopologicalSpace R]
    [CompactSpace T] [CompactSpace R]
    {G : Grid} {K : ℝ≥0∞} {W : Weights T} {E : Set ℝ} [CompactSpace E] {m : ℕ}

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 500000

def pullWeights (W : Weights T) (σ : C(R,T)) : Weights R where
  ω := W.ω.comp σ
  ρ := W.ρ.comp σ
  w := W.w.comp σ
  ω_pos t := W.ω_pos (σ t)
  ρ_nonneg t := W.ρ_nonneg (σ t)
  w_pos t := W.w_pos (σ t)

theorem pull_le (σ : C(R,T)) (k : ℝ) (f : C(T,Jet E m)) :
    weight (pullWeights W σ) K k (f.comp σ) ≤ weight W K k f :=
  (atFreq (pullWeights W σ) K k).envelope_le _ _ (weight_nonneg _ _ _ _)
    (fun t => (atFreq W K k).le_envelope k f (σ t))

theorem pull_finite (σ : C(R,T)) (u : Space G K W E m) :
    Capped.Finite G K (pullWeights W σ) (fun i => (coeff u i).comp σ) :=
  Summable.of_nonneg_of_le (fun _ => weight_nonneg _ _ _ _)
    (fun _ => pull_le σ _ _) (hasSum_weight u).summable

theorem pull_norm (σ : C(R,T)) (u : Space G K W E m) :
    ‖(pull_finite σ u).toSpace‖ ≤ ‖u‖ := by
  rw [Capped.Finite.norm]
  exact hasSum_le (fun _ => pull_le σ _ _) (Summable.hasSum (pull_finite σ u)) (hasSum_weight u)

def pull (σ : C(R,T)) : Space G K W E m →L[ℂ] Space G K (pullWeights W σ) E m :=
  LinearMap.mkContinuous
    { toFun u := (pull_finite σ u).toSpace
      map_add' u v := by
        refine Capped.ext fun i => ?_
        rw [coeff_add,Capped.Finite.coefficient,Capped.Finite.coefficient,
          Capped.Finite.coefficient,coeff_add]
        rfl
      map_smul' c u := by
        refine Capped.ext fun i => ?_
        rw [RingHom.id_apply,coeff_smul,Capped.Finite.coefficient,
          Capped.Finite.coefficient,coeff_smul]
        rfl }
    1 (fun u => (pull_norm σ u).trans_eq (one_mul _).symm)

theorem pull_coeff (σ : C(R,T)) (u : Space G K W E m) (i : ℤ) :
    coeff (pull σ u) i = (coeff u i).comp σ := congrFun (pull_finite σ u).coefficient i

theorem pull_contracts (σ : C(R,T)) (u : Space G K W E m) :
    ‖pull σ u‖ ≤ ‖u‖ := pull_norm σ u

theorem synth_pull (σ : C(R,T)) (u : Space G K W E m) (x : ℝ) (t : R) :
    synth G K (pullWeights W σ) E m x t (pull σ u) = synth G K W E m x (σ t) u := by
  rw [← (synth_hasSum _ _ _).tsum_eq,← (synth_hasSum _ _ _).tsum_eq]
  exact tsum_congr fun i => by rw [wave,pull_coeff]; rfl

end GsqgSingular.GraphLevel.Lattice
