/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphKernelFourier

@[expose] public section

/-!
# First harmonic in the frozen graph

The minus sign is the sign of the displacement in (nl:wave).
The horizontal phase argument has already been scaled.
-/

noncomputable section
namespace GsqgSingular.GraphKernel

def firstWave (f : ℝ → ℂ) (z : Point) : ℝ :=
  -2 * (phase z.1 * f z.2).re

end GsqgSingular.GraphKernel
