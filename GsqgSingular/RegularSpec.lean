/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.ClosedHolder
public import GsqgSingular.ObservedSpec

@[expose] public section

/-! # The complete Eulerian statement on the closed interval -/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.ClosedTrace

open MeasureTheory
open scoped ContDiff

/-- Sobolev continuity written using integrals and periodic test functions.
The time argument runs through both closed endpoints. -/
def SobolevPath (T p : ℝ) (u : Velocity) : Prop :=
  ∀ t ∈ Icc 0 T,
    (∀ φ : Field, SmoothPeriodic φ → ∀ L : Point →L[ℝ] ℝ, ∀ e : Point,
      let F := fun x => φ x * L (fderiv ℝ (u t) x e) + L (u t x) * fderiv ℝ φ x e
      IntegrableOn F cell ∧ (∫ x in cell, F x) = 0) ∧
    IntegrableOn (fun x => ‖u t x‖ ^ p) cell ∧
    IntegrableOn (fun x => ‖fderiv ℝ (u t) x‖ ^ p) cell ∧
    (∀ s ∈ Icc 0 T,
      IntegrableOn (fun x => ‖u s x - u t x‖ ^ p) cell ∧
      IntegrableOn (fun x => ‖fderiv ℝ (u s) x - fderiv ℝ (u t) x‖ ^ p) cell) ∧
    Tendsto (fun s => ∫ x in cell, ‖u s x - u t x‖ ^ p) (𝓝[Icc 0 T] t) (𝓝 0) ∧
    Tendsto (fun s => ∫ x in cell, ‖fderiv ℝ (u s) x - fderiv ℝ (u t) x‖ ^ p)
      (𝓝[Icc 0 T] t) (𝓝 0)


def Traces (α T : ℝ) (θ : Path) (u : Velocity) (z : Field) : Prop :=
  let F := fun t => if t < T then θ t else z
  ContinuousSlices T F ∧
  ContinuousSlices T (fun t => fderiv ℝ (F t)) ∧
  (∀ γ ∈ Ioo 0 (α-1), Holder T γ (fun t x =>
    (fderiv ℝ (F t) x (1,0),fderiv ℝ (F t) x (0,1)))) ∧
  (∀ γ ∈ Ioo (0:ℝ) 1, Holder T γ u) ∧
  (∀ p : ℝ, 0 < p → SobolevPath T p u) ∧
  (∀ x : Point,
    (ContDiffAt ℝ ∞ z x ↔ x ∉ range lattice) ∧
    (ContDiffAt ℝ ∞ (u T) x ↔ x ∉ range lattice)) ∧
  (∀ L : ℝ, ¬ ∀ᶠ x : Point in 𝓝[≠] 0, dist (u T x) (u T 0) ≤ L * dist x 0) ∧
  (¬ DifferentiableAt ℝ (u T) 0) ∧
  SpatialJets T F u

end GsqgSingular.ClosedTrace


namespace GsqgSingular

/-- The regular and terminal times of a single solution. -/
def RegularBreakdownAt (α T : ℝ) : Prop :=
  ∃ (f : Field) (θ : Path) (u : Velocity) (z : Field) (E M : ℝ),
    PointHistory α T f θ u z E M ∧ ClosedTrace.Traces α T θ u z

end GsqgSingular
