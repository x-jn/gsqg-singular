/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyRun
public import GsqgSingular.LateIterationCarrier
public import GsqgSingular.LateIterationResponse
public import GsqgSingular.LateIterationSelected

@[expose] public section

/-!
# One selected run and its three initial paths

The actual nonlinear operator is used in both the source and the
iteration. The lifted primitive and harmonic tail determine the seed.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.MovingProfile

open Horizontal Horizontal.VerticalJet Propagator
open LateGraph LateIteration
open StripTimes (nextScale)
open Band (density)
open PacketBudget (cap)
open EarlyEnergy.Stream.Joining (Run)
open Carrier.Principal (primitive down)
open Carrier.Lift.Allowance (shellPath)

set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1300000
set_option maxRecDepth 6500

variable {α ε R E l Q C : ℝ} {φ χ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]
  {m b d p : ℕ} {w : StripProfile α ε φ} {σ : Band.Scales (α-1) R ε}
  {F : ℝ → ℂ} {Z : Carrier.Coeff}

def run (A : Motion (nextScale l) E)
    {U Y W} (ho : A.Solver w σ m b d C U Y W)
    (hm : 0 < m) (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
    (hχ : GraphKernel.Window χ) (H M : ℝ) (clock : ℝ → ℝ)
    (f : Packet α ε m b d A H M)
    (Bhat : C((A.clock α b d).Time,ℝ))
    (E₀ E₁ : Packet α ε m b d A H M → Packet α ε m b d A H M)
    (s : Carrier.Solution α ε A.f (nextScale l^(-40:ℝ)) φ F p Z)
    (r : Carrier.Region α ε A.f φ)
    (V : C(Icc A.s (0:ℝ), Jet (domain ε) (m+1))) :
    Run α ε M H l (A.clock α b d) m p :=
  let N := LateIteration.potential w hm hp hχ A Bhat E₀ E₁ f
  let S := ho.scheme hm hp hχ H M N
  let P := A.clock α b d
  { clock := clock
    scheme := S
    row := S.initial (seedU A m b d H M s r V) (seedV A m b d H M s r V)
      (seedD w A m b d H M s r V)
    lead := primitive (grid H l) (ENNReal.ofReal (cap M l)) P.W w.width w.thin
      (down (show 0+m ≤ m+1 by omega) V)
    tail := shellPath P (grid H l) (cap M l) m (s.prim_regular r)
    coeff := Carrier.prim α ε A.f (nextScale l^(-40:ℝ)) φ p Z }

end GsqgSingular.MovingProfile
end
