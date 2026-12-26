/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileResult
public import GsqgSingular.FirstProfileContinuous

@[expose] public section

/-!
# Joint output map of the first strip

At fixed scale a single window and a single matrix space work for
the entire parameter set. No spatial derivatives of differences of
the exterior sources are needed to get this topology.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set Filter GraphLevel SmoothStability FrameChain
open scoped Real ContDiff Topology

variable {X : Type*} [TopologicalSpace X]
  {α b δ γ f M P e E D : ℝ} {d : WaveBounds} {K H : ℕ → ℝ}
  {a g : X → Path} {N : ℕ} {u : ℝ → ℂ} {φ : ℝ → ℝ} {Z : X → Event → ℝ}

def snapshot (h : ∀ x, State α b δ f γ M d K (a x) (g x)) (x : X) : Smooth :=
  ⟨g x 0,(h x).regular 0 ⟨le_rfl,(Scales.T_pos b).le⟩⟩

def matrixMap (α b δ : ℝ) (g : X → Path) (h : Continuous fun z : X × Icc 0 (Scales.T b) =>
    matrix α δ (g z.1) z.2) : C(X,C(Icc 0 (Scales.T b),MovingFrame.Mat)) :=
  ContinuousMap.curry ⟨_,h⟩

structure Assignment (α b δ f γ M : ℝ) (d : WaveBounds) (K : ℕ → ℝ) (a g : X → Path) :
    Prop where
  state : ∀ i, State α b δ f γ M d K (a i) (g i)
  ready : TrialUpdate.ready (TrialUpdate.box b δ K 0) (snapshot state)
  continuous : Continuous fun z : X × Icc 0 (Scales.T b) => matrix α δ (g z.1) z.2

theorem Assignment.pair (h : Assignment α b δ f γ M d K a g) :
    Continuous (fun i => (snapshot h.state i,matrixMap α b δ g h.continuous i)) :=
  (smooth_continuous h.ready).prodMk (matrixMap α b δ g h.continuous).continuous

theorem assignment (ha : 1 < α) (hu : α < 2) (h : Band.Bump e φ) (he : e ≤ 1/10)
    (hP : 0 < P) (hδ : 0 < δ) (hd : δ ≤ 1) (hs : δ*P = 2*π)
    (hK : ∀ i, 0 ≤ K i) (hsmall : D * FirstStretch.freq (Scales.L b 0) ≤ 1/32)
    (G : ∀ i, GraphData α (Scales.L b 0) P δ f e D E N H φ u (a i) (Z i))
    (hc : UniformGraph e (Scales.T b) Z)
    (hstate : ∀ i, State α b δ f γ M d K (a i)
      (scalar hP (Scales.T b) f δ (signedDensity φ) (Z i))) :
    Assignment α b δ f γ M d K a
      (fun i => scalar hP (Scales.T b) f δ (signedDensity φ) (Z i)) := by
  have ht := Scales.T_pos b
  have h₀ : (0:ℝ) ∈ Icc 0 (Scales.T b) := ⟨le_rfl,ht.le⟩
  have h₁ : -(Scales.T b) ∈ Icc (-(Scales.T b)) 0 :=
    left_mem_Icc.mpr (neg_nonpos.mpr ht.le)
  have hw := period_large hδ hd hs
  obtain ⟨B,hB,hb,_⟩ := density_bounds h
  have hn := normalized h he
  have A := fun i => (G i).admissible
  have hz (i : X) (s : ℝ) (hs : s ∈ Icc (-(Scales.T b)) 0) (x) (y) (hy : y ∈ bands e) :=
    ((G i).size s hs x y hy).trans hsmall
  refine ⟨hstate,?_,?_⟩
  · exact initial_ready hP hw hδ hd hs ht hK A hn hB hb hc
      (fun i => hz i _ h₁) (fun i => (G i).odd _ h₁)
      (fun i => (hstate i).regular 0 h₀) (fun i => (hstate i).start)
  · exact matrix_continuous ha hu hP hw hδ hs ht A hn hB hb hc hz
      (fun i => (hstate i).regular)

end GsqgSingular.FirstProfile
