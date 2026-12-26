/- Jianuo Xu, 2026. CC BY 4.0. Uses graph levels from
   x-jn/gsqg-blowup, Gsqg/LevelGraph.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. -/
module

public import GsqgSingular.WaveClockTransport
public import GsqgSingular.GraphLevelProfile
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

/-!
# A strip graph as a graph in physical time

The pullback preserves the spatial differential on the two closed bands.
Consequently the slope condition passes unchanged to the physical graph,
including the endpoints of each band and of the time interval.
-/

noncomputable section
namespace GsqgSingular.TimeChange

open Set GsqgSingular.GraphLevel
open scoped ContDiff

def eventClock (T : ℝ) (v : ℝ → ℝ) (z : Event) : Event :=
  ((clock T v z.1.1, z.1.2), z.2)

def physicalGraph (T : ℝ) (v : ℝ → ℝ) (Z : Event → ℝ) : Event → ℝ :=
  Z ∘ eventClock T v

theorem slice_physicalGraph (T : ℝ) (v : ℝ → ℝ) (Z : Event → ℝ) (t : ℝ) :
    slice (physicalGraph T v Z) t = slice Z (clock T v t) := rfl

namespace Change

variable {a T e t : ℝ} {v p : ℝ → ℝ} {Z : Event → ℝ} (h : Change a T v)
include h

theorem clock_C1 (hat : a < T) (hv : ContinuousOn v (Icc a T)) :
    ContDiffOn ℝ 1 (clock T v) (Icc a T) := by
  have hu := uniqueDiffOn_Icc hat
  exact (contDiffOn_one_iff_derivWithin hu).mpr
    ⟨fun _ ht => (h.derivative _ ht).differentiableWithinAt,
      hv.congr (fun t ht => (h.derivative t ht).derivWithin (hu t ht))⟩

theorem maps_shape (J : Set ℝ) :
    MapsTo (eventClock T v) (shape (Icc a T) J) (shape (span a T v) J) :=
  fun _ hw => ⟨⟨h.forward hw.1.1,trivial⟩,hw.2⟩

theorem event_C1 (hat : a < T) (hv : ContinuousOn v (Icc a T)) (J : Set ℝ) :
    ContDiffOn ℝ 1 (eventClock T v) (shape (Icc a T) J) := by
  have htime : ContDiffOn ℝ 1 (fun z : Event => clock T v z.1.1) (shape (Icc a T) J) :=
    (h.clock_C1 hat hv).comp contDiffOn_fst.fst (fun _ hw => hw.1.1)
  exact (htime.prodMk contDiffOn_fst.snd).prodMk contDiffOn_snd

/-- Both spatial directions are unchanged. This formula differentiates
the graph within its actual label bands. -/
theorem spatial_graph (hat : a < T) (A : Admissible e (span a T v) p Z)
    {w : Event} (hw : w ∈ shape (Icc a T) (bands e)) (dx dy : ℝ) :
    fderivWithin ℝ (physicalGraph T v Z) (shape (Icc a T) (bands e)) w ((0,dx),dy) =
      fderivWithin ℝ Z (shape (span a T v) (bands e)) (eventClock T v w) ((0,dx),dy) := by
  have hm := h.maps_shape (bands e)
  have d := hasFDerivWithinAt_id (𝕜 := ℝ) (s := shape (Icc a T) (bands e)) w
  have ds := (h.derivative _ hw.1.1).comp_hasFDerivWithinAt (t := Icc a T) w d.fst.fst (fun _ hx => hx.1.1)
  have hd := (A.smooth.differentiableOn one_ne_zero _ (hm hw)).hasFDerivWithinAt.comp w
    ((ds.prodMk d.fst.snd).prodMk d.snd) hm
  have he := congrArg (fun L : Event →L[ℝ] ℝ => L ((0,dx),dy))
    (hd.fderivWithin (unique_shape (uniqueDiffOn_Icc hat) (unique_bands A.positive) _ hw))
  refine he.trans ?_
  change fderivWithin ℝ Z (shape (span a T v) (bands e)) (eventClock T v w)
    ((v w.1.1 • (0 : ℝ),dx),dy) = _
  rw [smul_zero]

theorem admissible_graph (hat : a < T) (hv : ContinuousOn v (Icc a T))
    (A : Admissible e (span a T v) p Z) :
    Admissible e (Icc a T) p (physicalGraph T v Z) := by
  have hm := h.maps_shape (bands e)
  refine ⟨A.positive,A.narrow,A.density,A.odd,A.support,
    A.smooth.comp (h.event_C1 hat hv _) hm,fun _ hw => A.small _ (hm hw),?_⟩
  intro w hw
  rw [h.spatial_graph hat A hw]
  exact A.slope _ (hm hw)

/-- Evaluating levels commutes with restricting to a physical time slice. -/
theorem slice_levels (ht : t ∈ Icc a T) (p lam : ℝ → ℝ) (Z : Event → ℝ) :
    slice (W p lam (physicalGraph T v Z)) t =
      slice (W p (lam ∘ physical a T v) Z) (clock T v t) := by
  funext z
  simp only [slice,W,levels,H,scaled,physicalGraph,eventClock,Function.comp_apply,h.left ht]

end Change

/-- The frequency is C¹ up to both endpoints when the stretch and
longitudinal strain obey the frame equation. -/
theorem frequency_C1 {a T f : ℝ} {g χ : ℝ → ℝ} (hat : a < T)
    (hg : ∀ t ∈ Icc a T, 0 < g t) (hχ : ContinuousOn χ (Icc a T))
    (hd : ∀ t ∈ Icc a T, HasDerivWithinAt g (χ t * g t) (Icc a T) t) :
    ContDiffOn ℝ 1 (freq f T g) (Icc a T) := by
  have hu := uniqueDiffOn_Icc hat
  have dl (t : ℝ) (ht : t ∈ Icc a T) := freq_derivative f T (hg t ht) (hd t ht)
  have hl : ContinuousOn (freq f T g) (Icc a T) := fun _ ht => (dl _ ht).continuousWithinAt
  exact (contDiffOn_one_iff_derivWithin hu).mpr
    ⟨fun _ ht => (dl _ ht).differentiableWithinAt,
      ((continuousOn_const (c := (-2:ℝ)) |>.mul hχ).mul hl).congr
        (fun t ht => (dl t ht).derivWithin (hu t ht))⟩

end GsqgSingular.TimeChange
