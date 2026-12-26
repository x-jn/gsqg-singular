/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphModeDistance
public import GsqgSingular.SlowGraphAgreement

@[expose] public section

/-!
# Arbitrary fixed orders for varying continuous inputs

The solution at a low order is held fixed. Increasing the required order
only changes the scale threshold and the Banach representative used to
estimate this same path.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1150000
open Set Filter
open scoped ENNReal ContDiff Topology
namespace GsqgSingular.SlowGraph
open Causal StripTimes

variable {α ε A B H lo : ℝ} {m : ℕ}

/-- At each fixed order, represent the chosen graph in the corresponding
weighted space and obtain the moment, scalar and continuity estimates for
that representative. Neither the lower bound on l nor the exponent of the
polynomial moment is required to be the same at different orders. -/
theorem all_orders (P : Profile α ε m) (hA : 0 < A) (hH : 0 ≤ H) (hB : 1 ≤ B)
    (hlo : 0 < lo) (hi ρ b : ℝ) (n : ℕ) :
    ∀ᶠ l in atTop,
      ∃ h : Prepared (P.atOrder (Nat.succ_pos n)) A H B lo hi
          (max 1 (ρ+1)) (max (n+1) ⌈b⌉₊) l,
      ∀ {T : ℝ} {Z : Type*} [TopologicalSpace Z] [FirstCountableTopology Z]
        {S : Z → Strip T H l} {X : Z → C(Time T, PreparedOld.Input α B l)}
        (d : Parameter.Inputs S X lo hi),

        (∀ z, (S z).conclusion (P.atOrder (Nat.succ_pos n)) A ρ b (X z) (d.response h z)) ∧
        (∀ {R a} (h₀ : Prepared P A H B lo hi R a l) z,
          Clock.graphPath (d.response h₀ z) = Clock.graphPath (d.response h z) ∧
          (S z).close P A n (d.response h₀ z)) ∧
        (∀ z, ((S z).clock α A h.large).PhysicalBound (PreparedOld.grid H l) ε (n+1)
          ρ b (sizeScale l) (Clock.graphPath (d.response h z))) ∧
        Continuous (d.physicalDistance h ρ b) ∧
        (∀ z, HasSum (fun j => d.differenceMode h ρ b j z) (d.physicalDistance h ρ b z)) ∧
        ∀ z, Tendsto (fun z' => d.physicalDistance h ρ b (z',z)) (𝓝 z) (𝓝 0) ∧
          Tendsto (fun z' => d.physicalDistance h ρ b (z,z')) (𝓝 z) (𝓝 0) := by
  filter_upwards [continuous_selection (P.atOrder (Nat.succ_pos n)) (n := n) le_rfl
    hA hH hB hlo hi ρ b] with l h
  obtain ⟨h,hv⟩ := h
  refine ⟨h,?_⟩
  intro T Z _ _ S X d
  have hb : b ≤ (max (n+1) ⌈b⌉₊ : ℕ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  refine ⟨fun z => ((hv d).1 z).1,?_,fun z => Strip.physical_bound ((hv d).1 z).1,
    d.physical_uniform h (le_max_left _ _) (le_max_right _ _) (le_max_left _ _) hb⟩
  intro R a h₀ z
  have hg := h₀.agree h (S z) (d.lower z) (d.upper z) (X z) rfl rfl
  have hw := h₀.agree_profile h (S z) (d.lower z) (d.upper z) (X z) rfl rfl
  refine ⟨hg,?_⟩
  unfold Strip.close Parameter.Inputs.response
  rw [hw]
  exact ((hv d).1 z).2.1

end GsqgSingular.SlowGraph
