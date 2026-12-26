/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationResponses
public import GsqgSingular.LateIterationSeedDynamics

@[expose] public section

/-!
# Properties of the three initial paths

In both the temporal and spatial equations the same localized
primitive is used. Continuity is in the full coefficient norm on
one interval containing all the moving intervals.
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

variable {α ε R c₀ d l M J : ℝ} {φ χ : ℝ → ℝ}
  {H : ℕ → ℝ} {w : StripProfile α ε φ} {σ : Band.Scales (α-1) R ε}
  [IsProbabilityMeasure (density φ)]
  {I : Type} [TopologicalSpace I] {Z : Program w σ c₀ d H}
  {W : Z.Cell l} {D : I → Motion (nextScale l) (clockPower α)}
  (v : Responses W D)

variable {B : ℕ → ℝ} {t : ℝ} {n : ℕ}

theorem initial_regular (s : Standard Z D M J B t n) (i : I) :
    (Parity 1 (v.u M J i) ∧ Parity (-1) (v.x M J i) ∧ Parity 1 (v.velocity M J i)) ∧
      PreparedYoung.Packet.Spatial (v.u M J i) (v.x M J i) ∧
      PreparedYoung.Packet.Temporal (v.u M J i) (v.velocity M J i) := by
  have hw := W.on_motion (D i) (v.freq i)
  exact seed_dynamics w (D i) 14 (energyOrder α) (jetOrder α) J M
    hw.2.2.2.1 hw.1 (v.U i) ((s i).cells 14 0 (Nat.zero_le _))
    σ hw.2.1 hw.2.2.1 (v.bounds i).2 (v.reflect i)

theorem initial_tracked (s : Standard Z D M J B t n) :
    let K := Icc (-(q l ^ 2)) (0:ℝ)
    Tracked K (Q := fun i => clockAt (D i)) (v.u M J) ∧
      Tracked K (Q := fun i => clockAt (D i)) (v.x M J) ∧
      Tracked K (Q := fun i => clockAt (D i)) (v.velocity M J) := by
  intro K
  rcases isEmpty_or_nonempty I with h | hI
  · exact ⟨continuous_iff_continuousAt.mpr fun i => (h.false i).elim,
      continuous_iff_continuousAt.mpr fun i => (h.false i).elim,
      continuous_iff_continuousAt.mpr fun i => (h.false i).elim⟩
  let i₀ := Classical.choice hI
  let P := fun i => clockAt (D i)
  let h : 0 + 14 ≤ 15 := by decide
  let U := fun i => Carrier.Principal.down h (v.U i)
  let V := fun i => Carrier.Principal.rate w (D i).scalePath (D i).shearPath (U i)
  have hh : Continuous (fun i => (P i).h) := by
    have he : (fun i => (P i).h) = fun _ => (P i₀).h := by
      funext i
      exact congrArg (fun f => FirstScale.growth f (nextScale l)) (v.same_freq i i₀)
    rw [he]
    exact continuous_const
  obtain ⟨hu,hv⟩ := Carrier.Principal.parametric_down w (energyOrder α) (jetOrder α)
    h v.params (U := v.U) v.uniform
  exact PreparedYoung.Packet.initial_tracked K P (grid J l) (cap M l) 14
    (fun i => (W.on_motion (D i) (v.freq i)).2.2.2.1)
    (fun i => (W.on_motion (D i) (v.freq i)).1) (cap_nonneg M l) (radius α 30 l) U V
    (fun i => (s i).cells 14 0 (Nat.zero_le _)) v.starts
    (continuous_const (y := 1/(nextScale l)^78)) hh i₀
    (fun i => v.same_freq i i₀) (fun _ => rfl) hu hv

end GsqgSingular.TrialChoice.Responses
