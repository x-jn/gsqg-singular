/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateTraceDependence
public import GsqgSingular.LateProfileCost

@[expose] public section

/-!
# A continuous high-order modulus on the physical bands

The optimal nonnegative bound is attained. Nonemptiness follows
from the separate bounds on the two fields. This permits a
continuous modulus on arbitrary topological parameter spaces.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.LateProfile.Initial
open Horizontal Horizontal.VerticalJet Horizontal.Capped Propagator
open GraphLevel

open Estimates (Bounded)
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {F : X → Field}
    {ε B : ℝ} {n : ℕ}

theorem optimal {f : Field} (h : Bounded (Estimates.domain ε) n B f) :
    ∃ d : ℝ, 0 ≤ d ∧ Bounded (Estimates.domain ε) n d f ∧
      ∀ r, 0 ≤ r → Bounded (Estimates.domain ε) n r f → d ≤ r := by
  let S := {r : ℝ | 0 ≤ r ∧ Bounded (Estimates.domain ε) n r f}
  have h₀ : S.Nonempty := ⟨|B|,abs_nonneg _,h.enlarge (le_abs_self _)⟩
  have h₁ : ∀ r ∈ S, 0 ≤ r := fun _ hr => hr.1
  refine ⟨sInf S,le_csInf h₀ h₁,⟨h.reg,?_⟩,fun _ hr hb =>
    csInf_le (show BddBelow S from ⟨0,h₁⟩) ⟨hr,hb⟩⟩
  exact fun k hk z hz => le_csInf h₀ fun _ hr => hr.2.bound k hk z hz

theorem Varies.modulus (h : Varies ε n F) (he : 0 < ε)
    (hf : ∀ x, ∃ B, Bounded (Estimates.domain ε) n B (F x)) :
    ∀ x, ∃ δ : X → ℝ, Continuous δ ∧ δ x = 0 ∧
      ∀ y, Bounded (Estimates.domain ε) n (δ y) (F y - F x) := by
  have hs : UniqueDiffOn ℝ (Estimates.domain ε) := uniqueDiffOn_univ.prod (unique_bands he)
  choose C hC using hf
  intro x
  choose δ hd hδ hmin using fun y => optimal ((hC y).sub (hC x) he)
  refine ⟨δ,?_,le_antisymm (hmin x 0 le_rfl ?_) (hd x),hδ⟩
  · apply continuous_iff_continuousAt.mpr
    intro y
    refine Metric.continuousAt_iff'.mpr fun r hr => ?_
    filter_upwards [h y (r/2) (half_pos hr)] with z hz
    have h₁ := hmin z (r/2 + δ y) (add_nonneg (half_pos hr).le (hd y))
      (by
        rw [show F z - F x = (F z - F y) + (F y - F x) by abel]
        exact Primitive.add_bound hs hz (hδ y))
    have h₂ := hmin y (δ z + r/2) (add_nonneg (hd z) (half_pos hr).le)
      (by
        rw [show F y - F x = (F z - F x) - (F z - F y) by abel]
        exact (hδ z).sub hz he)
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith only [h₁,h₂,hr]
  rw [sub_self]
  exact bounded_zero le_rfl

end GsqgSingular.LateProfile.Initial
