/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelUniformJets
public import GsqgSingular.GraphLevelLatticeJoint

@[expose] public section

/-!
# Uniform spatial convergence along a varying choice of times

The time argument may depend jointly on the data and a compact
parameter. Clamping to a moving subinterval is a special case.
-/

noncomputable section
open Set Filter
open scoped ENNReal Real Topology
namespace GsqgSingular.GraphLevel.Lattice
open Horizontal Horizontal.Capped Horizontal.VerticalJet

variable {a ε : ℝ} {G : Grid} {K : ℝ≥0∞} {W : Weights (Window a)}
    {m n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 500000

theorem uniform_spatial (ha : a ≤ 0) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hω : ∀ t, W.ω t = 1) {u : X → Space G K W (domain ε) m}
    (hu : Continuous u) {s : X → Y → Window a} (hs : Continuous (Function.uncurry s))
    (i : X) (d : ℝ) (hd : 0 < d) :
    ∀ᶠ b in 𝓝 i, ∀ t, Estimates.Bounded (Estimates.domain ε) m d
      (slice (graph ha (u b)) (s b t) - slice (graph ha (u i)) (s i t)) := by
  have hr (Z : Event → ℝ) (t : ℝ) : Estimates.rescale Z t 1 = slice Z t := by
    funext z
    simp only [Estimates.rescale,slice,one_mul]
  have hN := G.positive
  have hP : 0 < 2*π*(G.N:ℝ) := by positivity
  refine Estimates.uniform_jets (f := fun b t => slice (graph ha (u b)) (s b t))
    he hP ?_ (fun b t y _ => periodic ha (u b) (s b t) y) ?_ i d hd
  · intro b t
    simpa only [hω,hr] using
      (graph_bound ha he he' (u b) (s b t)).reg
  · intro j hj
    let Z := X × Y × Estimates.Cell ε (2*π*(G.N:ℝ))
    have h₁ : Continuous (fun q : Z => s q.1 q.2.1) :=
      hs.comp (continuous_fst.prodMk continuous_snd.fst)
    have h₂ : Continuous (fun q : Z => (q.2.2.1.val,q.2.2.2.val)) :=
      (continuous_subtypeVal.comp continuous_snd.snd.fst).prodMk
        (continuous_subtypeVal.comp continuous_snd.snd.snd)
    simpa only [hω,hr,Function.comp_apply] using
      joint_spatial ha he he' hj (hu.comp (continuous_fst : Continuous (Prod.fst :
        Z → X))) h₁ h₂ (fun q => q.2.2.2.property)

theorem uniform_temporal (ha : a < 0) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hω : ∀ t, W.ω t = 1) {u : X → Space G K W (domain ε) m}
    {v : X → Space G K W (domain ε) n} (hf : ∀ i, Evolves (u i) (v i))
    (hv : Continuous v) {s : X → Y → Window a} (hs : Continuous (Function.uncurry s))
    (i : X) (d : ℝ) (hd : 0 < d) :
    ∀ᶠ b in 𝓝 i, ∀ t, Estimates.Bounded (Estimates.domain ε) n d
      (slice (timeDerivative a (graph ha.le (u b))) (s b t) -
       slice (timeDerivative a (graph ha.le (u i))) (s i t)) := by
  filter_upwards [uniform_spatial ha.le he he' hω hv hs i d hd] with b hb
  intro t
  apply (hb t).congr
  intro z hz
  have h (c : X) := ((hf c).time ha.le (s c t) z.1 (show z.2 ∈ bands ε from hz.2)).derivWithin
    (uniqueDiffOn_Icc ha _ (s c t).property)
  exact congrArg₂ (· - ·) (h b) (h i)

end GsqgSingular.GraphLevel.Lattice
