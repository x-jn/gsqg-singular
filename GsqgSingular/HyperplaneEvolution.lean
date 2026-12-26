module

public import GsqgSingular.HyperplaneGraphWindow
public import GsqgSingular.HyperplaneNormalized
public import GsqgSingular.HyperplaneOperator
public import GsqgSingular.HyperplaneStarSelect
public import GsqgSingular.HyperplaneSigned

@[expose] public section

/-!
# Energy evolution, graph selection and frozen inverses

The declarations live in `GsqgSingular.Hyperplane`. The two real
coordinates are `(P, Q/i)` on the reflection-invariant subspace.
Two copies represent an arbitrary complex Fourier coefficient.
`graphEquiv` sends the doubled real energy space to `FullGraph ν`,
the complex L² space on the two strips. It multiplies norms by √2.
`graphFlat_ae` identifies the flat operation with multiplication by
the sign of the strip. `graphBracket_inner` fixes the normalization
and conjugation convention of the bracket.

* `Evolution.energy_integral` and `Evolution.monotonicity_ae` use
  finite increments of a continuous family of quadratic forms.
  The source may be Bochner integrable. `Compatible.hyperplane`
  and `Compatible.selected_bound` allow a general complex isotropic
  terminal normal.
* `Schedule.graphSolution_iff` identifies solutions of the original
  kernel equation with solutions of the operator equation.
  `Schedule.graph_monotonicity_ae`, `Schedule.graph_hyperplane` and
  `Schedule.graph_control` give the corresponding graph statements.
  The last one includes the prescribed initial value, the endpoint
  condition, unique minimality and the length-independent estimate.
* `short_graph_inverse`, `short_graph_forward` and
  `short_graph_perturbation` give the short-window estimates.
  `Choice.graph_frozen` gives the equation and mixed endpoint
  conditions of the integral right inverse. `clock_short` uses the
  physical time change on the entire double window.
* `Window.fullPath_solves`, `Window.fullPath_terminal`,
  `Window.fullPath_start`, `Window.fullPath_unique` and
  `Window.fullPath_minimum` characterize the selected path even when
  the bracket is prescribed before the end of the interval.
  `select_double` and `select_graph` give the parity-weighted energy
  estimates. `clock_select_graph` specializes them to the physical
  time change. `select_full`, `trace_full`, `high_full` and `tiny_full`
  give the input, trace, high and low frequency bounds.
  `Window.negativePath_solves` and `Schedule.zero_graph` cover
  conjugate and zero Fourier inputs.
* `normalized_moving_wave` chooses the frequency, positive frozen
  graph, negative displacement and principal solution and gives
  the full graph energy estimates on the two time intervals.
* `graph_resolvent` and `graph_harmonic` solve the signed homological
  equation at frequency `l*j` and shift `n*(l*μ)`. `graph_inverse`
  and `harmonic_inverse` package the inverses as bounded complex-linear
  maps. `high_inverse` handles the quantitative gap above the cutoff.

The moving estimates in these modules are in L². Vertical regularity
requires the separate graph kernel and jet estimates.
-/
