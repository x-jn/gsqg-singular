/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationLift
public import GsqgSingular.LateIterationModulus
public import GsqgSingular.PropagatorCompatibility

@[expose] public section

/-!
# Uniform physical continuity of the selected initial jets

No derivative order here changes the choice of graph. The statement
uses the unscaled position on the circle and the two closed bands.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
open scoped Real ENNReal Topology
namespace GsqgSingular.LateGraph.Motion.Solver
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

open Propagator Hyperplane WeightedStep LateIteration MeasureTheory
open Band (density Scales)

variable {L E α ε R Q K C a : ℝ} {φ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]
  {w : StripProfile α ε φ} {σ : Scales (α-1) R ε} {m b c : ℕ}
  {Z : Type*} [TopologicalSpace Z] {D : Z → Motion L E} {G : Grid}
  {U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)} {Y : ℝ → Graph (density φ)}
  {F : ∀ z, Family ε m (D z).s} (p : ∀ z, (D z).Solver w σ m b c C U Y (F z))
  (hm : 0 < m) (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q) (hK : 0 ≤ K)
  (h : Motion.Parametric D a)
  (hf : ∀ x y, (D x).f = (D y).f) (hc : ∀ x y, (D x).c₀ = (D y).c₀)
  (hs : Continuous (fun x => (D x).s))
  {N : ∀ x, ((D x).clock α b c).Paths G K (domain ε) m}

include h hf hc hs

theorem jets_at_start (hn : Tracked (Icc a 0) N) (n : ℕ) :
    JetContinuous ε n (fun x => Capped.field
      ((p x).pick hm hp hK (N x)) ((D x).clock α b c).left) ∧
    JetContinuous ε n (fun x => Capped.field
      ((p x).pickGraph hm hp hK (N x)) ((D x).clock α b c).left) := by
  constructor
  · obtain ⟨g,hg,hd,hz⟩ := lifted_primitive p hm hp hK h hf hc hs hn n
    exact lifted_modulus (Q := fun x => (D x).clock α b c)
      (u := fun x => (p x).pick hm hp hK (N x))
      w.width w.thin h.start (fun x j => w.embed_value_eq (hg x j)) hd hz
  · obtain ⟨g,hg,hd,hz⟩ := lifted_graph p hm hp hK h hf hc hs hn n
    exact lifted_modulus (Q := fun x => (D x).clock α b c)
      (u := fun x => (p x).pickGraph hm hp hK (N x))
      w.width w.thin h.start (fun x j => w.embed_value_eq (hg x j)) hd hz

end GsqgSingular.LateGraph.Motion.Solver
