/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphData

@[expose] public section

/-!
# The same slow graph on the late interval

Restrict the full physical time path, including the one-sided equations
at the joining and final times. The admissibility and horizontal slope
use derivatives within the smaller interval.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1100000
open Set Filter
open scoped ENNReal ContDiff
namespace GsqgSingular.SlowGraph
open Causal EarlyEnergy GraphLevel

variable {T ε H l B R lo hi t : ℝ} {m a n : ℕ}
    {p : Tuning} {P : Profile p.α ε m}

namespace Clock
open Horizontal.Capped Horizontal.VerticalJet
variable {I : Set ℝ} {C : Clock T} {G : Grid} {q : ℝ → ℝ}
    {u : C.Paths G (domain ε) m}
    (h : Admissible ε (Icc 0 T) q (graphPath u))
    (hu : UniqueDiffOn ℝ I) (hs : I ⊆ Icc 0 T)

include h hu hs

theorem restrict_derivative {w : Event} (hw : w ∈ shape I (bands ε)) :
    fderivWithin ℝ (graphPath u) (shape I (bands ε)) w =
      fderivWithin ℝ (graphPath u) (shape (Icc 0 T) (bands ε)) w := by
  have hm : shape I (bands ε) ⊆ shape (Icc 0 T) (bands ε) :=
    fun _ hz => ⟨⟨hs hz.1.1,hz.1.2⟩,hz.2⟩
  exact fderivWithin_subset hm (((hu.prod uniqueDiffOn_univ).prod (unique_bands h.positive))
    w hw) (h.smooth.differentiableOn one_ne_zero w (hm hw))


theorem admissible_on : Admissible ε I q (graphPath u) := by
  have hm : shape I (bands ε) ⊆ shape (Icc 0 T) (bands ε) :=
    fun _ hz => ⟨⟨hs hz.1.1,hz.1.2⟩,hz.2⟩
  refine ⟨h.positive,h.narrow,h.density,h.odd,h.support,h.smooth.mono hm,
    fun w hw => h.small w (hm hw),fun w hw => ?_⟩
  rw [restrict_derivative h hu hs hw]
  exact h.slope w (hm hw)

theorem horizontal_on (ht : t ∈ I) : HorizontalBound I ε (graphPath u) t (uniformDX u) := by
  intro x y hy
  have hw : ((t,x),y) ∈ shape I (bands ε) := ⟨⟨ht,trivial⟩,hy⟩
  rw [restrict_derivative h hu hs hw]
  exact horizontalBound h (hs ht) x y hy

end Clock

namespace Prepared
variable (h : Prepared P p.C H B lo hi R a l) (d : FrameData p H lo hi l)
    (ht : 0 < d.T) {X : ℝ → PreparedOld.Input p.α B l}
    (hX : ContinuousOn X (Icc 0 d.T))

def sheet := Clock.graphPath (h.graph d ht hX)

theorem scalar_eq :
    h.scalar d ht hX = scalarPath (signedDensity P.φ) d.lam (h.sheet d ht hX) := rfl


theorem sheet_admissible :
    Admissible ε (Icc 0 d.T) (signedDensity P.φ) (h.sheet d ht hX) := by
  have hc := h.graph_conclusion d ht hX
  unfold Strip.conclusion at hc
  exact hc.admissible

theorem window_admissible (hs : d.S < d.T) :
    Admissible ε (Icc d.S d.T) (signedDensity P.φ) (h.sheet d ht hX) :=
  Clock.admissible_on (h.sheet_admissible d ht hX) (uniqueDiffOn_Icc hs)
    (Icc_subset_Icc_left d.time.1)

theorem window_horizontal (hs : d.S < d.T) (ht' : t ∈ Icc d.S d.T) :
    HorizontalBound (Icc d.S d.T) ε (h.sheet d ht hX) t (Clock.uniformDX (h.graph d ht hX)) :=
  Clock.horizontal_on (h.sheet_admissible d ht hX) (uniqueDiffOn_Icc hs)
    (Icc_subset_Icc_left d.time.1) ht'

theorem sheet_thin (t : ℝ) : LateProfile.Thin ε (h.sheet d ht hX) t :=
  (frame d ht h.frequency).thin (h.graph_conclusion d ht hX) h.toReady.size_le t

theorem sheet_odd (ht' : t ∈ Icc 0 d.T) :
    ∀ x, ∀ y ∈ bands ε, h.sheet d ht hX ((t,-x),-y) = -h.sheet d ht hX ((t,x),y) := by
  have hc := h.graph_conclusion d ht hX
  unfold Strip.conclusion at hc
  exact fun x y _ => hc.odd ⟨t,ht'⟩ (x,y)


theorem sheet_size (hR : 0 ≤ R) (ha : m ≤ a) (ht' : t ∈ Icc 0 d.T) :
    Estimates.Bounded (Estimates.domain ε) m (2^m * sizeScale l)
      (Estimates.rescale (h.sheet d ht hX) t (d.lam t)) := by
  have hc := h.graph_conclusion d ht hX
  unfold Strip.conclusion at hc
  have hv := Clock.rescaled P.positive P.small
    (h.moment_order (frame d ht h.frequency) d.frequency.1 hR ha)
    (h.graph d ht hX) ⟨t,ht'⟩
  exact hv.enlarge (mul_le_mul_of_nonneg_left hc.small (by positivity : 0 ≤ (2:ℝ)^m))

theorem sheet_bound (hR : 0 ≤ R) (ha : m ≤ a) (hn : n ≤ m) (ht' : t ∈ Icc 0 d.T) :
    Estimates.Bounded (Estimates.domain ε) n 1
      (Estimates.rescale (h.sheet d ht hX) t (d.lam t)) :=
  ((h.sheet_size d ht hX hR ha ht').truncate hn).enlarge h.toReady.derivative_bound

theorem window_equation (ht' : t ∈ Icc d.S d.T) :
    GraphEquation (Icc d.S d.T) ε (P.physical (PacketBudget.radius p.α 20 l))
      (signedDensity P.φ) d.lam (h.sheet d ht hX) t
      (TimeChange.speed p.α (StripTimes.q l*d.P) d.T d.F.g t) (TimeChange.transverse d.F t)
      (PreparedOld.stream p.C H (d.lam t) (X t)) := by
  have hc := h.graph_conclusion d ht hX
  unfold Strip.conclusion at hc
  have hi : Icc d.S d.T ⊆ Icc 0 d.T := Icc_subset_Icc_left d.time.1
  exact fun x y hy => (hc.equation ⟨t,hi ht'⟩ x y hy).mono hi

end Prepared

end GsqgSingular.SlowGraph
