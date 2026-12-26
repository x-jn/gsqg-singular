/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.Spec

@[expose] public section

/-! # Classical competitors with a continuous velocity -/

noncomputable section
open Set
open scoped ContDiff
namespace GsqgSingular

/-- A continuously differentiable scalar and continuous velocity, including
one-sided transport at both ends of the closed interval. -/
structure ClassicalSolution (α : ℝ) (f : Field) (S : ℝ) (θ : Path) (u : Velocity) : Prop where
  positive : 0 < S
  initial : θ 0 = f
  regular : ContDiffOn ℝ 1 θ.uncurry (Icc 0 S ×ˢ (univ : Set Point))
  continuous : ContinuousOn u.uncurry (Icc 0 S ×ˢ (univ : Set Point))
  periodic : ∀ t ∈ Icc 0 S, Periodic (θ t)
  velocityPeriodic : ∀ t ∈ Icc 0 S, Periodic (u t)
  law : ∀ t ∈ Icc 0 S, VelocityLaw α (θ t) (u t)
  transport : ∀ t ∈ Icc 0 S, ∀ x,
    HasDerivWithinAt (fun r => θ r x) (-(fderiv ℝ (θ t) x (u t x))) (Icc 0 S) t

/-- Only the reference trajectory is required to be smooth. -/
def ClassicalUniqueness (α : ℝ) : Prop :=
  ∀ {S : ℝ} {f : Field} {θ ψ : Path} {u v : Velocity},
    Solves α f S θ u → ClassicalSolution α f S ψ v →
    EqOn ψ θ (Icc 0 S) ∧ EqOn v u (Icc 0 S)

end GsqgSingular
