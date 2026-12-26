/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SmoothLimit

@[expose] public section

/-! # Spatial regularity at a terminal time away from the lattice -/

noncomputable section
open Filter Set Metric
open scoped ContDiff Topology
namespace GsqgSingular.OffCenter

/-- The radius can depend on the observation point. At every fixed order the
bound and the threshold in the sequence are independent of time. -/
def LocalBounds (T : ℝ) (F : ℕ → Path) : Prop :=
  ∀ x ∉ range lattice, ∃ r > 0, ∀ m : ℕ, ∃ B : ℝ, ∀ᶠ n in atTop,
    ∀ t ∈ Ico 0 T, ∀ w : List Bool, w.length ≤ m → ∀ y ∈ closedBall x r,
      |SmoothLimit.differential w (F n t) y| ≤ B

/-- Spatial derivatives of every order, jointly continuous on the closed
time interval and the punctured domain of the periodic lift. -/
def SpatiallySmooth (T : ℝ) (f : Path) : Prop :=
  (∀ t ∈ Icc 0 T, ∀ x ∉ range lattice, ContDiffAt ℝ ∞ (f t) x) ∧
    ∀ m : ℕ, ContinuousOn (fun z : ℝ × Point => iteratedFDeriv ℝ m (f z.1) z.2)
      (Icc 0 T ×ˢ (range lattice)ᶜ)

end GsqgSingular.OffCenter
