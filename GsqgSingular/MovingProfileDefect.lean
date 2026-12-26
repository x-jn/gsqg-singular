/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedOldField
public import GsqgSingular.PreparedYoungTrial
public import GsqgSingular.LateProfileResult
public import GsqgSingular.EarlyProfileConcrete

@[expose] public section

/-! # Full physical defect including both unmasked exterior velocities -/

noncomputable section
open Set
namespace GsqgSingular.MovingProfile

open PacketBudget (radius mass)
open EarlyProfile (affine)
open EarlyKernel (Kd)
open LateProfile (defect)

def fullResidual (α l a T m C₀ C : ℝ) (v lam χ β : ℝ → ℝ)
    (O : ℝ → PreparedOld.Input α C₀ l) (θ U : Path) (n : ℕ) : Prop :=
  ∀ t ∈ Icc a T, GlobalEnergy.SupBound 1 n
    (defect (Icc a T) (v t)
      (affine χ β t + PreparedOld.speed m C (lam t) (O t) +
        PreparedYoung.velocity α (radius α 20 l) (θ t))
      (Kd α (radius α 20 l) (U t)) U t) (Real.exp (-2000*mass m l))

def fullRegular (α l a T m C₀ C : ℝ) (v lam χ β : ℝ → ℝ)
    (O : ℝ → PreparedOld.Input α C₀ l) (θ U : Path) : Prop :=
  ∀ t ∈ Icc a T, ContDiff ℝ (6:ℕ)
    (defect (Icc a T) (v t)
      (affine χ β t + PreparedOld.speed m C (lam t) (O t) +
        PreparedYoung.velocity α (radius α 20 l) (θ t))
      (Kd α (radius α 20 l) (U t)) U t)

end GsqgSingular.MovingProfile
end
