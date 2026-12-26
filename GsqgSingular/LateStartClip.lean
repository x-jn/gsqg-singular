/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.LateStartNorm
public import GsqgSingular.Horizontal.LatticeTime

@[expose] public section

/-!
# Exact restriction of the capped lattice to the two time intervals

Continuous retractions onto the closed intervals preserve the common
endpoint. Pull back all three weights alongside every lattice coefficient.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000

open Set Real
open scoped ENNReal
namespace GsqgSingular.LateStart
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

structure Clip (P : Moving) (U : Set ℝ) where
  time : C(P.Time,P.Time)
  inside : ∀ t, (time t : ℝ) ∈ U
  fixed : ∀ t : P.Time, (t:ℝ) ∈ U → time t = t

namespace Clip

variable (P : Moving)

def early : Clip P P.I where
  time := ⟨fun t => ⟨min (t:ℝ) (-P.S), le_min t.property.1 P.early,
    (min_le_left ..).trans t.property.2⟩, by fun_prop⟩
  inside t := ⟨le_min t.property.1 P.early,min_le_right ..⟩
  fixed _ ht := Subtype.ext (min_eq_left ht.2)

def late : Clip P P.J where
  time := ⟨fun t => ⟨max (t:ℝ) (-P.S), t.property.1.trans (le_max_left ..),
    max_le t.property.2 (neg_nonpos.mpr P.Spos.le)⟩, by fun_prop⟩
  inside t := ⟨le_max_right ..,max_le t.property.2 (neg_nonpos.mpr P.Spos.le)⟩
  fixed _ ht := Subtype.ext (max_eq_left ht.1)

variable {P} {U : Set ℝ} (c : Clip P U)
    {E : Set ℝ} [CompactSpace E] {m : ℕ} {G : Grid}
    {K : ℝ≥0∞} {W : Weights P.Time}

def weights (W : Weights P.Time) : Weights P.Time where
  ω := W.ω.comp c.time
  ρ := W.ρ.comp c.time
  w := W.w.comp c.time
  ω_pos _ := W.ω_pos _
  ρ_nonneg _ := W.ρ_nonneg _
  w_pos _ := W.w_pos _

def pre (E : Set ℝ) [CompactSpace E] (m : ℕ) :
    C(P.Time,Jet E m) →ₗ[ℂ] C(P.Time,Jet E m) where
  toFun u := u.comp c.time
  map_add' _ _ := rfl
  map_smul' _ _ := rfl


def pull (G : Grid) (K : ℝ≥0∞) (W : Weights P.Time) (E : Set ℝ) [CompactSpace E]
    (m : ℕ) : Transform G K K W (c.weights W) E m m where
  symbol _ := c.pre E m
  cost := 1
  nonneg := zero_le_one
  bound j u := by
    rw [one_mul]
    refine Weights.envelope_le _ _ _ (weight_nonneg ..) fun t => ?_
    exact (atFreq W K (G.freq j)).le_envelope _ u (c.time t)

abbrev apply (u : Space G K W E m) := (c.pull G K W E m).map u

theorem coeff_apply (u : Space G K W E m) (j : ℤ) (t : P.Time) :
    coeff (c.apply u) j t = coeff u j (c.time t) := by
  unfold apply
  rw [Transform.coefficient]
  rfl

theorem apply_le (u : Space G K W E m) : ‖c.apply u‖ ≤ ‖u‖ :=
  ((c.pull G K W E m).bound_apply u).trans_eq (one_mul _)

theorem exact_weight (K k : ℝ) (v : C(P.Time, Jet E m)) :
    weight (c.weights P.W) (ENNReal.ofReal K) k (c.pre E m v) = P.slice U K k v := by
  apply le_antisymm
  · refine Weights.envelope_le _ _ _ (P.slice_bounds ..).1 fun t => ?_
    rw [factor_eq]
    exact (P.slice_bounds ..).2.2 (c.time t) (c.inside t)
  · refine P.slice_le (weight_nonneg ..) fun t ht => ?_
    have h := (atFreq (c.weights P.W) (ENNReal.ofReal K) k).le_envelope k (c.pre E m v) t
    rw [factor_eq] at h
    change P.work K k v (c.time t) ≤ _ at h
    rwa [c.fixed t ht] at h


theorem exact_norm {K : ℝ} (u : P.Paths G K E m) :
    ‖c.apply u‖ = P.sliceMass U u := by
  rw [← (hasSum_weight (c.apply u)).tsum_eq]
  refine tsum_congr fun j => ?_
  unfold apply
  rw [Transform.coefficient]
  exact c.exact_weight K _ _

theorem clock_apply (σ : C(P.Time,ℂ)) (u : Space G K W E m) :
    c.apply ((clock G K W E m σ).map u) =
      (clock G K (c.weights W) E m (σ.comp c.time)).map (c.apply u) := by
  refine Capped.ext fun j => ContinuousMap.ext fun t => ?_
  rw [coeff_apply,clock_coeff,clock_coeff,coeff_apply]
  rfl

end Clip
end GsqgSingular.LateStart
