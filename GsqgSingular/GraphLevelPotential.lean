/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphKernel

@[expose] public section

/-! # Physical and graph potentials in (nl:D) -/

noncomputable section

namespace GsqgSingular.GraphLevel

open MeasureTheory
open GraphKernel (primitive)

/-- Physical convolution, with no imposed vertical truncation. -/
def potential (K : ℝ → ℝ → ℝ) (w : Field) (z : Point) : ℝ :=
  ∫ q : Point, K q.1 q.2 * w (z-q)

/-- Height difference between the two labels in (nl:D). -/
def separation (L : ℝ) (f : Field) (z q : Point) : ℝ :=
  z.2 - q.2 + f z - f (z.1 - L*q.1,q.2)

/-- The graph potential in (nl:D), extending the signed density by zero. -/
def graphPotential (K : ℝ → ℝ → ℝ) (L : ℝ) (p : ℝ → ℝ) (f : Field) (z : Point) : ℝ :=
  -(∫ r : ℝ, ∫ y : ℝ, p y * primitive K r (separation L f z (r,y)))

end GsqgSingular.GraphLevel
