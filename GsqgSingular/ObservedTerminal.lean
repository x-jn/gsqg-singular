/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.ObservedSpec
public import GsqgSingular.StrictPeakTerminal
public import GsqgSingular.StrictPeakWitness

@[expose] public section

/-! # The terminal law at the unique maximum -/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.StrictPeak

open Set MeasureTheory
open scoped ContDiff ENNReal NNReal
variable {α T : ℝ} {f z : Field} {θ : Path} {u : Velocity}
  {M : ℝ} {A B : ℝ → ℝ}

set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

theorem Outcome.at_peak (o : Outcome α T f θ u z M A B) (ht : TorusPeak T θ) :
    TerminalAtPeak α T f θ u z := by
  obtain ⟨hc,hp,_,_,_,_,hv,_⟩ := o.velocity
  exact ⟨fun t h => ⟨o.value t h,o.strict t h,(ht t h).2.2⟩,
    o.terminal_value,o.terminal_peak,o.regular,o.periodic,o.law,hc,
    hp _ (right_mem_Icc.mpr o.blowup.2.1.le),hv,o.trace,o.derivative,
    o.terminal_transport,o.critical,o.nonlip⟩

theorem Outcome.history (o : Outcome α T f θ u z M A B) (ht : TorusPeak T θ)
    {E : ℝ} (h : Witness α T f θ u E M) (hc : CurlLaws T u) : PointHistory α T f θ u z E M :=
  ⟨o.at_peak ht,hc,h.blowup.1,h.even,h.initial,h.blowup.2.1,h.blowup.2.2.1,
    h.maximal,h.no_extension,h.diverges,h.no_smooth_extension,h.solves,h.smooth,
    h.unique,h.bounded,h.hamiltonian,h.dynamics⟩

theorem Outcome.breakdown (o : Outcome α T f θ u z M A B) (ht : TorusPeak T θ)
    {E : ℝ} (h : Witness α T f θ u E M) (hc : CurlLaws T u) : PointBreakdownAt α T :=
  ⟨f,θ,u,z,E,M,o.history ht h hc⟩

end GsqgSingular.StrictPeak
