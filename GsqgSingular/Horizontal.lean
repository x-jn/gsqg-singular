/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.Cutoff
public import GsqgSingular.Horizontal.GraphLevel
public import GsqgSingular.Horizontal.MixedPath
public import GsqgSingular.Horizontal.Paired
public import GsqgSingular.Horizontal.Product
public import GsqgSingular.Horizontal.Radius
public import GsqgSingular.Horizontal.Scale
public import GsqgSingular.Horizontal.Static
public import GsqgSingular.Horizontal.Transport

@[expose] public section

/-!
# Horizontal Fourier analysis for the singular strip

* `Horizontal.Weights.Space` is the complete space in (nl:mass).
  `mass_eq_integral` identifies its norm. `fixed_mass` gives the one-time case.
* `Horizontal.Weights.product_space` gives multiplication at total order.
  `lift_kernel` gives the frequency pushforward as a bounded multilinear map.
* `Horizontal.KernelData.operator` applies the construction to the singular
  graph kernel. Each slot may have its own time weight and frequency measure.
* `Horizontal.KernelData.response_exists` constructs the analytic map for
  mixed, pure Lebesgue and lattice measures. `Response.identity` identifies
  its synthesis with the physical graph potential increment.
* `Horizontal.KernelData.paired_identity` and `paired_linearization` specialize
  the result to the actual bump, real graph and normalized Green kernel.
* `Horizontal.Weights.diff` implements every admissible mixed derivative.
  `Response.transport_identity` identifies the order-lowering operator
  with the physical horizontal derivative of the graph potential.
* `Horizontal.admissible_of_mass` supplies the smallness hypotheses for
  the level-set argument given the required space-time regularity.
-/
