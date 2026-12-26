/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateAnalyticDefs
public import GsqgSingular.LateGraphShear
public import GsqgSingular.LateLipschitzShear
public import GsqgSingular.LateStartDefs

@[expose] public section

/-!
# The potential correction on a moving lattice
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set
open scoped ENNReal

namespace GsqgSingular.LateAnalytic
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

variable {P : Moving} {G : Grid} {K α ε : ℝ} {φ : ℝ → ℝ} {m : ℕ}
    (w : Propagator.StripProfile α ε φ) (hr : P.r₀ ≤ 1)
    (S : Moving.Stretch P) (D : KernelData ε m) (B Bhat : C(P.Time,ℝ))
    (E₀ E₁ : P.Paths G K (domain ε) m → P.Paths G K (domain ε) m)

/-- The two exterior maps include the factor ν⁻¹. Only the old exterior
potential and the local graph potential have background subtractions. -/
def nonlinear (f v : P.Paths G K (domain ε) m) : P.Paths G K (domain ε) m :=
  LateStart.nonlinear ((Moving.vertical (Moving.shear w m (B-Bhat))).act G K)
    (LateLipschitz.bilinear w hr Bhat) (S.Q D) E₀ E₁ f v

theorem nonlinear_eq (f v : P.Paths G K (domain ε) m) :
    nonlinear w hr S D B Bhat E₀ E₁ f v =
      (Moving.vertical (Moving.shear w m (B-Bhat))).act G K v +
      LateLipschitz.bilinear w hr Bhat f v +
      (1/2:ℂ) • LateLipschitz.bilinear w hr Bhat v v +
      (S.Q D (f+v) - S.Q D f) + (E₀ (f+v) - E₀ f) + E₁ (f+v) := rfl

end GsqgSingular.LateAnalytic
