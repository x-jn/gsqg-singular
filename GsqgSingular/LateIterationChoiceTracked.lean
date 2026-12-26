/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationChoice
public import GsqgSingular.LateIterationBand
public import GsqgSingular.LateIterationPrimitive
public import GsqgSingular.LateGraphParameters

@[expose] public section

/-!
# Continuous dependence of the actual selection

The same signed choice at every frequency is used over the parameter
space. Starts may move. The end frequency and the duration coefficient
stay fixed. No continuity of the selectors as abstract functions is
assumed.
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

theorem graph_mode (hn : Tracked (Icc a 0) N) (x : Z) (j : ℤ) :
    ModeLimit w a (𝓝 x) (s' := fun y => (D y).s) (coeff ((p x).pickGraph hm hp hK (N x)) j)
      (fun y => coeff ((p y).pickGraph hm hp hK (N y)) j) := by
  have hg (j : ℤ) (_ : j ∈ active G K) := zero_limit
    (Q := fun x => (D x).clock α b c) (v := fun y => coeff (N y) j)
    h.start hs (hn.coefficient j) x
  exact (p x).mode_limit (A' := D) (F' := F)
    (N := N x) (N' := N) (X := (p x).pickGraph hm hp hK (N x))
    (X' := fun y => (p y).pickGraph hm hp hK (N y))
    p ((p x).pick_coeff hm hp hK (N x))
    (fun y => (p y).pick_coeff hm hp hK (N y))
    (fun y => hf y x) (fun y => hc y x) (h.start x) h.start
    (h.scale x) (h.shear x) (hs.tendsto x) hg j

theorem graph_tracked (hn : Tracked (Icc a 0) N) :
    Tracked (Icc a 0) (fun x => (p x).pickGraph hm hp hK (N x)) := by
  refine tracked_finite (active_finite G K)
    (fun x => (p x).pick_off hm hp hK (N x)) fun j => ?_
  simp_rw [clamped]
  refine continuous_iff_continuousAt.mpr fun x => ?_
  exact (graph_mode p hm hp hK h hf hc hs hn x j).1

omit hf hc hs [IsProbabilityMeasure (density φ)] in
theorem scalar_continuous (α : ℝ) (b c : ℕ) :
    Continuous fun x => ((D x).stretch α b c).scalar.comp
      (clamp (Icc a 0) ((D x).clock α b c)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact Complex.continuous_ofReal.comp
    (((h.scale_continuous α b c).comp continuous_fst).eval continuous_snd)

theorem pick_tracked (hn : Tracked (Icc a 0) N) :
    Tracked (Icc a 0) (fun x => (p x).pick hm hp hK (N x)) ∧
    Tracked (Icc a 0) (fun x => (p x).pickGraph hm hp hK (N x)) ∧
    Tracked (Icc a 0) (fun x => (p x).pickVelocity hm hp hK (N x)) := by
  have hx := graph_tracked p hm hp hK h hf hc hs hn
  have hz := (h.full_tracked w hm hp b c hx).add hn.low
  have hd : Tracked (Icc a 0) (fun x => (p x).pickVelocity hm hp hK (N x)) :=
    hz.finite_clock (c := fun x => ((D x).stretch α b c).scalar)
      (scalar_continuous h α b c)
      (fun x => (p x).pickVelocity_off hm hp hK (N x))
  exact ⟨tracked_primitive (Q := fun x => (D x).clock α b c)
    h.start hs hx hd (fun x => ((p x).picked hm hp hK (N x)).support)
    (fun x => ((p x).picked hm hp hK (N x)).formula),hx,hd⟩

end GsqgSingular.LateGraph.Motion.Solver
