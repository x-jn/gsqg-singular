/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.ClassicalTraceSpec

@[expose] public section

/-! # Quantitative Eulerian assertions stated in the physical variables -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace GsqgSingular

/-- A single solution, including a classical terminal face, the spatial
increment laws and the four temporal envelopes. -/
def QuantitativeBreakdownAt (α T : ℝ) : Prop :=
  ∃ (f : Field) (θ : Path) (u : Velocity) (z : Field) (E M : ℝ),
    PointHistory α T f θ u z E M ∧ ClosedTrace.Traces α T θ u z ∧
    CurlEnvelopes T u ∧ IncrementOrders T u ∧
    let F := fun t => if t < T then θ t else z
    ClassicalSolution α f T F u ∧
    (∀ S ψ v, ClassicalSolution α f S ψ v →
      EqOn ψ F (Icc 0 (min S T)) ∧ EqOn v u (Icc 0 (min S T))) ∧
    ∀ t ∈ Icc 0 T,
      FiniteEnergy F u t ∧ mean (F t) = 0 ∧
      Measure.map (F t) (volume.restrict cell) = Measure.map f (volume.restrict cell) ∧
      (∀ p : ℝ, 0 ≤ p → IntegrableOn (fun x => |F t x| ^ p) cell ∧
        mean (fun x => |F t x| ^ p) = mean (fun x => |f x| ^ p)) ∧
      HasSum (fun k => 1/(Nat.cast 2 : ℝ) * (symbol α k * ‖fourier (F t) k‖ ^ 2)) E

end GsqgSingular
