/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationApplication
public import GsqgSingular.LateIterationStages
public import GsqgSingular.BareTangentBump

@[expose] public section

/-!
# Nonempty families for the actual packet iteration

This tests existence, parameter order and nontriviality of the selected
graph iteration. No two-dimensional physical trial is assumed or inferred.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
open scoped Real ENNReal Topology
namespace GsqgSingular.TrialChoice.Responses
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

open MeasureTheory Propagator LateIteration StripTimes PacketBudget
open Band (density)
open scoped ComplexConjugate


variable {α ε R : ℝ} {φ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]

theorem nonempty_example (w : StripProfile α ε φ) (σ : Band.Scales (α-1) R ε) :
    ∃ d > 0, ∃ H : ℕ → ℝ, ∀ c₀ ∈ Ioc (0:ℝ) 1, ∃ Z : Program w σ c₀ d H,
      ∀ M > 0, ∀ J ≥ 0, ∃ (B : ℕ → ℝ) (t : ℝ) (n : ℕ), (∀ i, 0 < B i) ∧ 0 < t ∧
        ∀ᶠ l : ℝ in atTop, Demonstration Z M J B t n l := by
  obtain ⟨d,hd,H,h⟩ := programs w σ
  refine ⟨d,hd,H,?_⟩
  intro c₀ hc
  obtain ⟨Z⟩ := h c₀ hc
  refine ⟨Z,?_⟩
  intro M hM J hJ
  obtain ⟨B,t,n,hB,ht,hs⟩ := stages Z taper_window hM hJ
  refine ⟨B,t,n,hB,ht,?_⟩
  filter_upwards [hs,demonstrate Z hd hM hJ (B := B) (t := t) (n := n)] with l h₁ h₂
  exact h₂ h₁

theorem all_exponents (ha : 1 < α) (hu : α < 2) :
    ∃ (R ε : ℝ) (φ : ℝ → ℝ) (w : StripProfile α ε φ) (σ : Band.Scales (α-1) R ε),
      have _hprob := w.bump.probability
      PV.Convolution.Growth.Gevrey univ φ ∧
      ∃ d > 0, ∃ H : ℕ → ℝ, ∀ c₀ ∈ Ioc (0:ℝ) 1, ∃ Z : Program w σ c₀ d H,
        ∀ M > 0, ∀ J ≥ 0, ∃ (B : ℕ → ℝ) (t : ℝ) (n : ℕ), (∀ i, 0 < B i) ∧ 0 < t ∧
          ∀ᶠ l : ℝ in atTop, Demonstration Z M J B t n l := by
  obtain ⟨R,e,he,h⟩ := Band.scales_exist (show α-1 ∈ Ioo (0:ℝ) 1 from
    ⟨sub_pos.mpr ha,by linarith⟩)
  obtain ⟨φ,hφ,hg⟩ := BareTangent.bump_gevrey he
  have σ := h e he le_rfl
  let w : StripProfile α e φ := ⟨ha,hu,hφ,σ.pos,σ.thin⟩
  let := w.bump.probability
  exact ⟨R,e,φ,w,σ,hg,nonempty_example w σ⟩

end GsqgSingular.TrialChoice.Responses
