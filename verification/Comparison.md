# Statement index

All names below have the prefix `GsqgSingular.` unless noted. The proof root [Solution](../Solution.lean) imports [Main](../GsqgSingular/Main.lean) and [Quantitative](../GsqgSingular/Quantitative.lean). The isolated [Challenge](../Challenge.lean) restates the specification using Mathlib alone.

## Twenty independent comparison statements

| Declaration | Source | Quantifiers and scope |
| --- | --- | --- |
| `main` | [Main](../GsqgSingular/Main.lean) | For each real $1<\alpha<2$ there exists one smooth periodic mean-zero datum with positive finite lifespan. |
| `prescribed` | [Main](../GsqgSingular/Main.lean) | The lifespan can be prescribed before choosing the datum. |
| `witnesses` | [OrbitWitness](../GsqgSingular/OrbitWitness.lean), [Main](../GsqgSingular/Main.lean) | One datum and solution, all regular intervals, nonextension, divergent Wiener integral, conservation and uniform speed bound. |
| `three_halves` | [Main](../GsqgSingular/Main.lean) | Existence at $\alpha=3/2$. |
| `first_exponent` | [Main](../GsqgSingular/Main.lean) | Existential quantification of an exponent strictly between one and two. |
| `point_breakdown` | [ObservedConclusion](../GsqgSingular/ObservedConclusion.lean) | For each prescribed lifespan the same solution has a flat maximum, continuous limiting fields, a terminal transport identity, critical loss and the stated curl laws. |
| `spatial_breakdown` | [OffConclusion](../GsqgSingular/OffConclusion.lean) | Adds joint continuity of every spatial derivative off the period lattice through the terminal time on the same trajectory. |
| `regular_breakdown` | [Regular](../GsqgSingular/Regular.lean) | On the same trajectory, continuity in all the indicated Hölder and Sobolev spaces, exact singular set of both terminal traces and failure of pointwise Lipschitz continuity. |
| `classical_uniqueness` | [ClassicalUnique](../GsqgSingular/ClassicalUnique.lean) | $1<\alpha\le2$. Every jointly $C^1$ scalar with continuous velocity and the same data as a smooth pair agrees with it on the common closed interval. Both pairs must satisfy the periodic equation and the multiplier law. |
| `classical_breakdown` | [ClassicalConclusion](../GsqgSingular/ClassicalConclusion.lean) | The chosen solution has a unique classical trace through the last time, with the equation at both time faces. Every such competitor reaching $T$ has velocity nondifferentiable at the origin at $T$. |
| `quantitative_breakdown` | [Quantitative](../GsqgSingular/Quantitative.lean) | For every $1<\alpha<2$ and $T>0$, one trajectory satisfies the full smooth-lifespan, closed regularity and uniqueness assertions, the four time envelopes, velocity increment orders and conservation up to and including $T$. |
| `localTheory` | [Local](../GsqgSingular/Local.lean) | $1<\alpha\le2$. Every smooth periodic datum has a unique maximal pair and positive lifespan. Finite lifespan implies integral divergence. |
| `through_iff` | [Local](../GsqgSingular/Local.lean) | For $S>0$, existence on $[0,S]$ is equivalent to $S<T_*$ for that same datum. |
| `finite_iff` | [Local](../GsqgSingular/Local.lean) | For smooth mean-zero data, existence of a blowup time is equivalent to finiteness of the lifespan. |
| `smooth_dynamics` | [Distribution](../GsqgSingular/Distribution.lean) | Conservation of mean zero, scalar square integral, distribution, range and Hamiltonian. Finite velocity energy at each smooth time. |
| `speed_gain` | [Distribution](../GsqgSingular/Distribution.lean) | $1<\alpha<2$. The velocity square integral for $\cos x+\cos(x+y)$ increases by at least $c t^2$ for some $c>0$ and all sufficiently small positive times. |
| `finite_cost` | [Checkpoint](../GsqgSingular/Checkpoint.lean) | Given $T_*<\infty$, every maximal trajectory has the divergence and logarithmic lower bounds. Even a jointly smooth continuation of just the scalar through $T_*$ is excluded. |
| `BlowupAt.rescale` | [Prescribe](../GsqgSingular/Prescribe.lean) | A blowup at $T$ gives one at any $P>0$ for $(T/P)f$. |
| `prescribed_iff_main` | [Prescribe](../GsqgSingular/Prescribe.lean) | Logical equivalence of the two existence statements. |
| `no_blowup_two` | [Endpoint](../GsqgSingular/Endpoint.lean) | Finite lifespan is excluded at $\alpha=2$. The proof constructs a stationary solution for every smooth datum. |

In `Solves` the right endpoint $S$ has a one-sided transport identity. Uniqueness includes the velocity and is required on the whole common interval. The zero Fourier mode is tested explicitly. The Hamiltonian uses `HasSum`, and the positive Wiener sum and integral take values in the extended nonnegative reals. The proof of `finite_cost` supplies finiteness at regular times before using real values there.

### Matching the terminal statements

The first theorem of the [paper](../paper/intro.tex) is covered by `quantitative_breakdown`. Its [specification](../GsqgSingular/QuantitativeSpec.lean) uses `PointHistory` for the half-open smooth solution and `ClosedTrace.Traces` for the spatial limits. The closed path is $F(t)=\theta(t)$ for $t<T$ and $F(T)=z$. All assertions about the velocity at $T$ concern the same $u(T)$. In particular, no singular value is assigned by differentiating a nonsmooth velocity at $T$ in the time-growth laws. All those observations use $t<T$.

* [ClassicalTrace](../GsqgSingular/ClassicalTrace.lean), [ClassicalCasimir](../GsqgSingular/ClassicalCasimir.lean) and [ClassicalHamiltonian](../GsqgSingular/ClassicalHamiltonian.lean) give the closed equation, the distribution identity and the weighted Fourier sum at the last face. The reference solution is smooth on every shorter interval. Uniqueness for the classical competitor follows there first, then by continuity at the endpoint. No assertion excludes a continuation in this weaker class.
* [Envelopes](../paper/envelopes.tex) treats $Z(t)=-\operatorname{curl}u(t,0)$ and $m(y)=|\{0\le t<T:Z(t)>y\}|$. The four normalized real limits inferior and superior in `CurlEnvelopes` are positive. Their proofs give bounds in both directions, excluding a default value of a real supremum. The weighted moment criterion and the two limits for subcritical moments are additional arguments in the paper.
* [Velocity increments](../paper/peakvelocity.tex) uses Euclidean distances. In `IncrementOrders`, pair distances use the equivalent maximum norm, and the cutoff supremum is taken on the lift. The sets are explicitly nonempty and bounded above. The two normalized logarithmic orders are $25/9$ and $625/144$ for every set of times containing $T$ and contained in $[0,T]$.
* The terminal homeomorphism and the direction of stretching can be studied on the same object by retaining `MainTheorems.complete_histories` and applying `FullResult.at_time` before projecting its conclusions. A separate existential theorem alone would not identify a common witness. The comparison list does not assert the full rescaled profile classification in [zoomprofile.tex](../paper/zoomprofile.tex).

## Further proved implications

* [SharpTrainOptimal](../GsqgSingular/SharpTrainOptimal.lean), `SharpTrain.optimal`. For $1<\alpha<2$ the sharp region for the ordered triadic inequality with collinear defect $D$ is $3\le C$ and $B\le C$ in $|E_3'|+BD\le C A_\alpha E_3$, with `hsEnergy` as the energy convention.
* [SharpTrainEffective](../GsqgSingular/SharpTrainEffective.lean), `SharpTrain.continuation_iff`, `effective_peak` and `log_charge`. For nonzero data and $0<T\le T_*$, finiteness of the charge with density $A_\alpha-D/E_3$ characterizes continuation through $T$. The peak and logarithmic estimates in the finite-life case also hold with this smaller density.
* [MonotoneBandResult](../GsqgSingular/MonotoneBandResult.lean), `Band.smooth_maximal_growth_uniform`. For each $\alpha_0>1$ below two, a single smooth frozen profile works on $[\alpha_0,2)$. At zero exterior shear the largest positive real growth rate among the specified modes is attained and comparable to $2-\alpha$. This concerns a frozen linear equation.
* [TrialInitialRows](../GsqgSingular/TrialInitialRows.lean), `TrialInitial.Placed.initial`. The mollified and periodically lifted profiles satisfy the sixth-order matching tests under the stated derivative bounds. This estimate takes the model profiles as input.
* [RecoveryEnergy](../GsqgSingular/RecoveryEnergy.lean), `RecoveryEnergy.eventual_criterion`. A conditional reduction to finite trials. The required `PreparedChoices` are quantified over all lengths and all positive clock thresholds. The conditional conclusion involves one smooth mean-zero datum with exact finite lifespan.

## From one strip to a maximal solution

| Declaration | Scope |
| --- | --- |
| [`Band.smooth_linear_result`](../GsqgSingular/BandSmoothResult.lean) | For each real $1<\alpha<2$ the frozen zero-shear equation on the vertical line has a compact smooth profile with a family of growing modes. The bounds on each jet order include the higher-harmonic inverse. |
| [`WeightedStep.simultaneous_steps`](../GsqgSingular/WeightedStepExamples.lean) | At any fixed order, for each sufficiently large $L$, the frozen and affine-shear equations have odd nonzero responses to explicit probes at all nonzero horizontal frequencies. Both use the same tuned mode. |
| [`TrialChoice.frozen`](../GsqgSingular/TrialChoiceWaves.lean) | At a fixed order and accuracy, select the wave, the carrier and the projection before specifying any admissible exterior motion. The nonautonomous inhomogeneous solution operator and the principal orbit may depend on that motion. |
| [`TrialChoice.admissibleTimes.exact`](../GsqgSingular/TrialChoiceFramed.lean) | Recovers both the frequency and the shear ratio at every point of the active physical interval. |
| [`TrialChoice.segments`](../GsqgSingular/TrialChoiceSegments.lean) | Given the early and late controls of `Joins`, splice the two physical fields and compare on each prefix ending at a stopping time. |
| [`TrialChoice.assembled_models`](../GsqgSingular/TrialChoiceAssembled.lean) | With the two profile selections, obtain physical margins and the finite comparison for all rows. |
| [`TrialChoice.at_band`](../GsqgSingular/TrialChoiceAt.lean) | Use a single profile, a common frequency interval, the seed rule and the moving rule to produce a symmetric finite-lifespan solution. |
| [`StripLimit.SymmetricSingularity.witness_at`](../GsqgSingular/OrbitWitness.lean) | Under the symmetric singularity hypothesis this gives the full assertion `WitnessAt α T` at each prescribed $T>0$, including an $L^\infty$ bound for velocity and all scalar moments on that same solution. |

### How the selections are discharged

The first strip uses `FirstProfile.first_seeds` and `uniform_seeds`. The moving strip uses `TrialChoice.lattice_estimates`. The constants in this estimate precede the choices of large base, row length, clock and trial. `TrialChoice.of_lattice` and `lateChoice.solution` supply the two selections to the finite and infinite constructions. The smooth profile itself is selected in `MainTheorems.selection`.

| Argument in the paper | Lean location and interface |
|---|---|
| Active band and propagator | [PropagatorEvolution](../GsqgSingular/PropagatorEvolution.lean), [TrialChoiceSharpLimit](../GsqgSingular/TrialChoiceSharpLimit.lean). The rate `sharp_limit` takes an infimum over shear coefficients on a prescribed interval. The set is nonempty and bounded below. |
| First periodic strip | [FirstProfileFinal](../GsqgSingular/FirstProfileFinal.lean) and [FirstProfileUniformSeeds](../GsqgSingular/FirstProfileUniformSeeds.lean). The single set of initial jet bounds is chosen before the truncation. |
| Exterior data and late iteration | [LateStart](../GsqgSingular/LateStart.lean), [LateIterationStages](../GsqgSingular/LateIterationStages.lean) and [TrialChoiceCoupled](../GsqgSingular/TrialChoiceCoupled.lean). The iteration evaluates the real capped lattice, with exterior inputs provided by the preceding layers and the younger scalar. |
| Projection and passage to physical fields | [MovingProfileMaterials](../GsqgSingular/MovingProfileMaterials.lean) and [TrialChoiceStage](../GsqgSingular/TrialChoiceStage.lean). These close the uniform packet estimates at the tuned frequencies. |
| Exact finite solutions | [CausalObservedModelsClose](../GsqgSingular/CausalObservedModelsClose.lean). A compact convex fixed point yields a complete finite row. The clock and comparison arguments recover the physical velocity and the evolution through the common time. |
| Selection of one datum | [CausalObservedJoint](../GsqgSingular/CausalObservedJoint.lean), [StrictPeakScale](../GsqgSingular/StrictPeakScale.lean). Compactness in all initial derivatives selects a subsequence. Smooth stability applies below its lifespan and a divergent terminal quantity rules out extension. Centering and scaling preserve the velocity relation. |
| Closed spatial regularity | [OffPrefixes](../GsqgSingular/OffPrefixes.lean), [OffExtract](../GsqgSingular/OffExtract.lean), [OffHistory](../GsqgSingular/OffHistory.lean). A fixed finite prefix has bounded Sobolev energies. The tail vanishes on balls about the support of its gradient. The original subsequence yields all derivative orders. |
| Terminal flow | [CausalObservedHome](../GsqgSingular/CausalObservedHome.lean). `History.completion` gives an area-preserving torus homeomorphism, local two-sided Lipschitz control off zero, and failure of every positive pointwise Hölder exponent for the inverse at zero. |

The construction uses the finite fixed points to produce a sequence of exact solutions. A convergent subsequence of the data provides a single limiting solution. The claims do not specify a finite fixed point as the datum of the limiting solution. The sharp rates and the terminal geometry describe the chosen trajectory. No assertions of universality follow.

### Reading the estimates

The formal proof sometimes retains larger costs before summing terms. For example, in `PacketBudget.grid_commutator` a stretch factor can appear once per input. The small amplitude absorbs this on the early interval, and on the late interval the stretch is bounded. The companion code also includes tests of isolated linear and finite-time phenomena. The main theorems above have no hypothesis requiring the existence of a growing mode, a solution operator or a model assignment.
