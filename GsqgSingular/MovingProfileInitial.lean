/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyTrace

@[expose] public section

/-! # Order-dependent graph estimates for a fixed initial trace -/

noncomputable section
namespace GsqgSingular.MovingProfile

open EarlyEnergy (Parameters order)
open EarlyEnergy.Stream.Joining (Initial InitialBounds)

def InitialInput (a : Parameters) (e l cut : ℝ) (φ : ℝ → ℝ)
    (A B r : ℕ → ℝ) (Wb U : Path) : Prop :=
  ∃ z : Initial a.α a.C a.H a.c e l φ,
    z.full = U cut ∧ z.slow = Wb cut ∧
      ∀ k, r k ≤ l → InitialBounds z (order k) (A k) (B k)

end GsqgSingular.MovingProfile
end
