/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergy
public import GsqgSingular.EarlyProfileUpgrade

@[expose] public section

/-!
# Higher derivatives of the previously selected packet

Changing the order changes the proof constants. The prescribed fields,
cutoff, kernel, clock and differential equation stay fixed. Uniqueness
on the closed physical interval transfers the higher spatial derivatives
to any chosen solution, including spatial derivatives of its time
derivative. No relation between the two scales' lower thresholds is used.
-/

noncomputable section
open Set Filter
namespace GsqgSingular.EarlyEnergy

/-- Higher orders may require larger constants for the slow and
joining profiles. These constants do not enter the equation. -/
def Parameters.adjust (a : Parameters) (D V : ℝ) : Parameters :=
  { a with D := max a.D D, V := max a.V V, slow := a.slow.trans (le_max_left _ _) }

variable {a : Parameters} {i j : ℕ} {l S D V : ℝ} {s : Stream} {g : Field} {W Z : Path}

def FrameData.reindex (d : FrameData (a.tune j) a.H a.lo a.hi l) (i : ℕ) (D V : ℝ) :
    FrameData ((a.adjust D V).tune i) a.H a.lo a.hi l :=
  ⟨d.T,d.P,d.c,d.τ,d.S,d.f,d.N,d.F,d.b,d.data,d.frequency,d.time,d.join,d.cont,d.bound⟩

namespace Stream

theorem Solution.raise_order (h : s.Solution (a.tune j) l S g W)
    (hz : s.Solution ((a.adjust D V).tune i) l S g Z) (he : EqOn Z W (Icc 0 S)) :
    s.Solution ((a.adjust D V).tune i) l S g W := by
  have hu : EqOn (Z-s.Wb) (W-s.Wb) (Icc 0 S) := by
    intro t ht
    rw [Pi.sub_apply,Pi.sub_apply,he ht]
  have hf : EqOn (s.src ((a.adjust D V).tune i) l Z) (s.src ((a.adjust D V).tune i) l W) (Icc 0 S) := by
    intro t ht
    rw [src_eq,src_eq,hu ht]
  have hd : EqOn (s.dt ((a.adjust D V).tune i) l Z) (s.dt ((a.adjust D V).tune i) l W) (Icc 0 S) := by
    intro t ht
    funext x
    simp only [dt,EarlyProfile.rightHandSide,vel_eq,hu ht,he ht]
  exact ⟨⟨hz.spatial.congr_interval hu,hz.src.congr_interval hf,h.compact,
    h.transport,h.difference⟩,h.range,h.terminal,h.even,h.drift,
    hz.profile.congr_interval he,hz.derivative.congr_interval hd⟩

end Stream

/-- Take an arbitrary path already constructed at any fixed order j.
After enlarging the lower size threshold for order i, the same path
has the higher regularity and bounds, provided the data at that order
are available. -/
theorem upgrade (a : Parameters) (i : ℕ) (D V : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ d : FrameData ((a.adjust D V).tune i) a.H a.lo a.hi l,
      ∀ Wb O Y g W, ∀ j : ℕ,
      (d.stream Wb O Y).Physical ((a.adjust D V).tune i) l d.S g →
      (d.stream Wb O Y).Solution (a.tune j) l d.S g W →
      (d.stream Wb O Y).Solution ((a.adjust D V).tune i) l d.S g W ∧
      (d.stream Wb O Y).EarlyBounds ((a.adjust D V).tune i) l d.S W i := by
  filter_upwards [FrameData.scale_ready ((a.adjust D V).tune i) a.H a.hi,on_prefix (a.adjust D V) i]
    with l h he d Wb O Y g W j hp hw
  obtain ⟨Z,hz⟩ := d.solution h a.positive hp
  have hu := d.unique h a.positive hp hz hw.range hw.profile hw.transport hw.terminal
  have hb := hw.raise_order (D := D) (V := V) hz hu
  exact ⟨hb,he d Wb O Y g W hp hb⟩

end GsqgSingular.EarlyEnergy
