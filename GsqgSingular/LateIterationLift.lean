/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationChoiceTracked
public import GsqgSingular.LateGraphTraceLift

@[expose] public section

/-!
# All-order traces for the same family of primitives

The represented initial jets are unique by injectivity of the
weighted embedding. Their continuity follows from the trace part
of the very same mode limit used for the moving graph.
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

theorem lifted_graph (hn : Tracked (Icc a 0) N) (n : ℕ) :
    ∃ g : Z → ℤ → Jet (domain ε) n,
      (∀ x j, w.embed n (g x j) =
        w.embed m (Moving.startAt ((p x).pickGraph hm hp hK (N x)) j)) ∧
      (∀ j, Continuous (fun x => g x j)) ∧
      (∀ x j, j ∉ active G K → g x j = 0) := by
  have hlim := graph_mode p hm hp hK h hf hc hs hn
  have hex (x : Z) (j : ℤ) : ∃ y : Jet (domain ε) n,
      w.embed n y = w.embed m (Moving.startAt ((p x).pickGraph hm hp hK (N x)) j) := by
    obtain ⟨z,_,hz,_⟩ := (hlim x j).2 n
    rw [extend_on _ (left_mem_Icc.mpr ((D x).clock α b c).interval)] at hz
    exact ⟨z,hz⟩
  choose g he using hex
  refine ⟨g,he,?_,?_⟩
  · intro j
    refine continuous_iff_continuousAt.mpr fun x => ?_
    obtain ⟨z,v,hz,hv,ht⟩ := (hlim x j).2 n
    have hz' : z = g x j := by
      apply w.embed_injective n
      rw [he,hz,extend_on _ (left_mem_Icc.mpr ((D x).clock α b c).interval)]
      rfl
    have hv' : v = fun y => g y j := by
      funext y
      apply w.embed_injective n
      rw [he,hv,extend_on _ (left_mem_Icc.mpr (D y).negative.le)]
      rfl
    rw [hz',hv'] at ht
    exact ht
  · intro x j hj
    apply w.embed_injective n
    rw [he,Moving.startAt,(p x).pick_off hm hp hK (N x) j hj,zero_apply,map_zero,map_zero]

theorem lifted_primitive (hn : Tracked (Icc a 0) N) (n : ℕ) :
    ∃ g : Z → ℤ → Jet (domain ε) n,
      (∀ x j, w.embed n (g x j) =
        w.embed m (Moving.startAt ((p x).pick hm hp hK (N x)) j)) ∧
      (∀ j, Continuous (fun x => g x j)) ∧
      (∀ x j, j ∉ active G K → g x j = 0) := by
  obtain ⟨g,he,hg,hz⟩ := lifted_graph p hm hp hK h hf hc hs hn n
  refine ⟨fun x => Moving.divide G (g x),?_,?_,?_⟩
  · intro x j
    exact Moving.Inverse.initial_lift ((p x).picked hm hp hK (N x)) (he x) j
  · intro j
    exact (continuous_const (y := (LateGraph.symbol (G.freq j))⁻¹)).smul (hg j)
  · intro x j hj
    change (LateGraph.symbol (G.freq j))⁻¹ • g x j = 0
    rw [hz x j hj,smul_zero]

end GsqgSingular.LateGraph.Motion.Solver
