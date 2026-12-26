module

public import GsqgSingular.PropagatorAutonomous
public import GsqgSingular.PropagatorFrozenContinuous
public import GsqgSingular.PropagatorFrozenLinear
public import GsqgSingular.PropagatorLocal
public import GsqgSingular.PropagatorSchedule
public import GsqgSingular.PropagatorClock
public import GsqgSingular.PropagatorClassical
public import GsqgSingular.PropagatorMass
public import GsqgSingular.PropagatorMassTopology
public import GsqgSingular.PropagatorProjected
public import GsqgSingular.PropagatorMotionTail
public import GsqgSingular.PropagatorJetMoving
public import GsqgSingular.PropagatorJetTrace
public import GsqgSingular.PropagatorClamp
public import GsqgSingular.PropagatorSourceSpace
public import GsqgSingular.PropagatorSelectionLimit
public import GsqgSingular.PropagatorWaveClassical

@[expose] public section

/-! # Nonautonomous propagation and analytic weights in evolution.tex

All statements live in `GsqgSingular.Propagator`. The convention for
`flow hA s t` is start at s and evaluate at t. For a continuous source
use `solve`, and for a Bochner integrable source use `solveInt`. The
same solution also satisfies the integral identity `duhamel` in either
time direction. The split solution `frozen` uses the two complementary
endpoint projections. `tracePath` selects a moving terminal bracket
using a continuous map from the graph space to the energy space.

The analytic estimates use β = 2 − α and positive frequency k. For
negative frequencies apply them to the conjugate at |k|. The frequency
measure in `ev_linn` can include the zero atom, with zero input and
output. The moving strip uses f = λ_f, h = λ_f μ, S = c₀ L/h,
sₑ = −S, and the horizon [−Q²,0]. The first strip uses T = L^40.
The radius divisor P = 1 gives ev:linear and 1 ≤ P ≤ L^20 gives ev:thin.

`moving_low_clock` and `moving_high_clock` give energy estimates from
the time-change hypotheses. The two first-strip estimates are
`first_low` and `first_high`. The graph estimates use the singular
kernel bound `ev_cut` and remove the purely imaginary multiplication
phase before controlling each derivative.

The `StripProfile` namespace uses the physical density of the two
bands. The pointwise generator intertwines with the energy equation
via `embed_generator`. The resulting `ev_jets` holds in either time
direction. Theorems `ev_trace` and `ev_trace_smooth` distinguish the
eventual polynomial bound at a given order from smoothness at each
fixed scale. Theorem `ev_wave` normalizes the leading mode once for
all admissible clocks. Theorems `jet_tendstoUniformlyOn`,
`ev_cont_selected` and `ev_cont_wave` give single-mode convergence
on the common time interval.

The cap affects only the exponential of `CappedSource`. Theorem
`sourceNorm_least` identifies its norm using the least controls.
Theorem `ev_discard` bounds the ordinary total-order norm of the
discarded tail, with the time supremum inside each lattice summand.
On a nondegenerate physical strip `physical_price` identifies this
least cost with the pointwise source norm `LateGraph.Moving.Y`.
The theorem `physical_discard` applies directly to that norm.
At a fixed finite cap, `tracked_source_iff` identifies continuity
of all the constantly extended coefficients in the common space
with convergence of the source cost on the moving intervals.
Theorem `tracked_selection` then gives continuous dependence of the
graph and all initial trace operators applied to the moving source.
It includes uniform convergence of the reconstructed spatial
derivatives on the two bands.

The path and source norms have explicit comparisons with the
underlying complete spaces. Theorem `movingMass_norm` uses the
selected frequencies, whereas `firstMass_norm` and `firstPrice_norm`
are untruncated. For the constant extension the physical graph
estimate `GraphExtension.graph_bound_selected` is independent of
the cap and the lattice spacing.
-/
