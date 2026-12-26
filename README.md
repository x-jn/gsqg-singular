# A cascade for the singular generalized SQG equation on the torus

Jianuo Xu · English paper and Lean 4 formalization

Submitted on 26 December 2026 as [Hexagon 2612.08235](https://hexagonmath.org/2612.08235). The [TeX source](paper/main.tex) is included here. The submission receipt and the automated proof checks do not constitute peer review.

For every real $1<\alpha<2$ and every $T>0$, there is a smooth, real, even, mean-zero initial scalar on $(\mathbb R/2\pi\mathbb Z)^2$ whose unique maximal smooth solution has lifespan exactly $T$. The unforced equation is

$$
\partial_t\theta+u\cdot\nabla\theta=0,\qquad
\widehat u(k)=i(-k_2,k_1)|k|^{\alpha-2}\widehat\theta(k)\quad(k\ne0),
\qquad \widehat u(0)=0.
$$

The scalar and velocity are jointly smooth on each closed subinterval up to any regular time. The speed is uniformly bounded. The scalar distribution and Hamiltonian are conserved through $T$. The velocity square integral stays bounded but is not generally conserved. Even the scalar alone has no smooth extension through $T$.

The construction selects a solution with a unique flat maximum at the origin at each regular time. The terminal traces of both fields are spatially smooth away from that point. Put $Z(t)=-\operatorname{curl}u(t,0)$. Then $(T-t)Z(t)$ tends to infinity. The lower and upper limits of $\log Z(t)/\log(1/(T-t))$ are $1$ and $25/16$. These orders describe this particular solution.

The closed scalar trace is jointly $C^1$ and satisfies the equation at $T$ with its one-sided time derivative. Its spatial gradient is continuous in every Hölder norm of order between $0$ and $\alpha-1$, with failure of the endpoint estimate at the origin. The velocity is continuous in $W^{1,p}$ for every $1\le p<\infty$ and in $C^\gamma$ for every $0<\gamma<1$. Its spatial derivative fails to exist at the terminal origin. Every classical pair with the same data, jointly $C^1$ scalar and continuous velocity agrees on the entire common interval up to $T$. Continuation in that weaker class is left open.

## How the construction selects the datum

Each finite truncation selects the waves, the strip amplitudes and the exterior velocity histories together. A change of clock makes the trial assignment meaningful even if a candidate has short lifespan. Uniform estimates at a fixed point recover the physical equation up to a common time. Compactness of the initial scalars in every derivative order selects one limiting datum. Smooth dependence identifies its evolution on each shorter interval. The lower bound on the actual curl rules out smooth extension.

The project extends the periodic construction below SQG and the strip method at SQG. For positive-order velocities the frozen instability terminates at finite exterior shear. A global transported comparison avoids an uncontrolled local cubic flux. The argument also records quantitative information about a single singular trajectory. See the [introduction](paper/intro.tex) for the comparison with forced, reduced, patch and lower-regularity problems.

## Lean entry points

The [periodic specification](GsqgSingular/Spec.lean) uses normalized Fourier coefficients on real periodic lifts. All names below have prefix `GsqgSingular.`. The [statement index](verification/Comparison.md) gives the exact scope and auxiliary results.

| Source | Theorems | Result |
|---|---|---|
| [Main](GsqgSingular/Main.lean) | `main`, `prescribed`, `witnesses` | All exponents, all positive lifespans, full solution and conservation laws |
| [ObservedConclusion](GsqgSingular/ObservedConclusion.lean) | `point_breakdown` | The prescribed solution and its curl, trace and time integrability laws |
| [OffConclusion](GsqgSingular/OffConclusion.lean) | `spatial_breakdown` | All spatial derivative orders on the closed interval off the origin |
| [Regular](GsqgSingular/Regular.lean) | `regular_breakdown` | Joint conclusion with closed-interval continuity in subcritical Hölder spaces and all finite Sobolev exponents of order one for velocity |
| [ClassicalUnique](GsqgSingular/ClassicalUnique.lean), [ClassicalConclusion](GsqgSingular/ClassicalConclusion.lean) | `classical_uniqueness`, `classical_breakdown` | Comparison with a smooth solution and uniqueness of the classical pair through its terminal face |
| [Quantitative](GsqgSingular/Quantitative.lean) | `quantitative_breakdown` | Strongest joint conclusion, including closed conservation, sharp time envelopes and spatial increment orders |
| [Local](GsqgSingular/Local.lean) | `localTheory`, `through_iff` | Maximal solution for arbitrary smooth data and extension criterion |
| [Checkpoint](GsqgSingular/Checkpoint.lean) | `finite_cost` | Necessary growth bounds at every finite smooth lifespan |
| [Distribution](GsqgSingular/Distribution.lean) | `smooth_dynamics`, `speed_gain` | Invariants and a solution with kinetic energy strictly above its initial value at all small positive times |
| [Endpoint](GsqgSingular/Endpoint.lean) | `no_blowup_two` | Stationarity at the excluded endpoint $\alpha=2$ |

## Reproduction

Lean 4.37.1 and Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` are pinned. Use a clean checkout. If the Mathlib cache is absent, run `lake exe cache get` with this manifest. For the principal results run

```sh
lake --no-build build +Mathlib:olean
lake build Solution
lake env lean verification/Blowup.lean
```

The [application file](verification/Blowup.lean) checks the equation and nonextension at $\alpha=3/2$, $T=1$, proves a concrete bound on the critical Wiener seminorm, and checks the center laws, terminal comparison, Hamiltonian and cutoff slopes at the same exponent and time. It also covers exponents arbitrarily close to both ends of the open interval.

For the full library, axiom report, independent statement comparison and kernel replay on a supported Linux host run

```sh
lake build
lake env lean verification/Blowup.lean > blowup.log
python3 -I scripts/audit.py --all --axioms blowup.log --require-comparison-names
lake comparator --json
lake check --paranoid --json
```

[Challenge.lean](Challenge.lean) specifies the comparison targets independently using Mathlib. The Comparator requires open proof bodies in this file. The default proof library and [Solution](Solution.lean) never import it. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. No additional mathematical results are assumed. See the [verification record](verification/record.md) for the exact checks, revisions and platform limitations.


## Paper and provenance

Run `python3 -I scripts/paper.py` with pdfLaTeX on PATH. This checks labels and citations and prepares two archives with identical TeX sources. The standalone bundle `output/gsqg-singular-tex.zip` also includes instructions and the license. A fresh extraction of the TeX-only bundle `output/gsqg-singular-hexagon.zip` is compiled three times with shell escape disabled to make `output/pdf/gsqg-singular.pdf`. See [the TeX instructions](paper/README.md) for a standalone build.

Jianuo Xu supplied the problem, directions and baseline references. OpenAI Codex (GPT-6), including parallel agents, developed the arguments, drafted the manuscript, implemented and adapted the Lean proofs and ran local checks. No independent human review of the new proof is recorded.

Original material is available under [CC BY 4.0](LICENSE). Adapted modules credit [Jianuo Xu's earlier project](https://github.com/x-jn/gsqg-blowup/tree/5315524442723829cee65b04dccfa85617ac1f0a), which concerns the range below SQG. For the endpoint construction see [Luis Silvestre's paper](https://hexagonmath.org/2612.02082v1) and [source](https://github.com/luissilvestre/sqg-lean/tree/755e0e178984c1e3c1dbb6cde032683c4e329c8e). The [five fixed-point modules](GsqgSingular/Vendor/Harfe/README.md) retain the MIT license and their original attribution. See [NOTICE.md](NOTICE.md) for additional source credits and dependencies.
