/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileClock
public import GsqgSingular.GraphKernelWave
public import GsqgSingular.GraphLevelBounds
public import GsqgSingular.PacketBudgetGeometry

@[expose] public section

/-! # Carrier comparison on the portion of the packet used by the velocity -/

noncomputable section
open Set
namespace GsqgSingular.MovingProfile

open TimeChange (clock)
open StripTimes (epsilon nextScale)
open PacketBudget (radius)
open GraphLevel (Event)
open GraphLevel.Estimates (domain rescale)
open GraphKernel (firstWave)

def carrierRemainder (Z : Event → ℝ) (t L r : ℝ) (u : ℝ → ℂ) : Field :=
  rescale Z t L - fun z => r * firstWave u (L*z.1,z.2)

def packetLocal (α e l a T S f : ℝ) (v lam : ℝ → ℝ) (Z : Event → ℝ) (u : ℝ → ℂ) : Prop :=
  ∀ t ∈ Icc a T, clock T v t ∈ Icc (-S) 0 →
    let r := amplitude l f (clock T v t)
    ∀ j ≤ 1, ∀ z ∈ domain e, |z.1| ≤ 2*radius α 20 l →
      ‖iteratedFDerivWithin ℝ j (carrierRemainder Z t (lam t) r u) (domain e) z‖ ≤
        nextScale l^(-75:ℝ)*r+epsilon l^2

end GsqgSingular.MovingProfile
end
