/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.ClassicalSpec
public import GsqgSingular.RegularSpec

@[expose] public section

/-! # A classical trace and the exact limit of smooth persistence -/

noncomputable section
open Set
namespace GsqgSingular

/-- There is a unique classical pair up to and including T. At T its
velocity is not differentiable at the spatial origin. The nonextension
in PointHistory concerns the smooth scalar, even without requiring a
velocity in its proposed extension. -/
def ClassicalBreakdownAt (α T : ℝ) : Prop :=
  ∃ (f : Field) (θ : Path) (u : Velocity) (z : Field) (E M : ℝ),
    PointHistory α T f θ u z E M ∧ ClosedTrace.Traces α T θ u z ∧
    let F := fun t => if t < T then θ t else z
    ClassicalSolution α f T F u ∧
    (∀ S ψ v, ClassicalSolution α f S ψ v →
      EqOn ψ F (Icc 0 (min S T)) ∧ EqOn v u (Icc 0 (min S T))) ∧
    ∀ S ψ v, ClassicalSolution α f S ψ v → T ≤ S →
      ¬ DifferentiableAt ℝ (v T) 0

end GsqgSingular
