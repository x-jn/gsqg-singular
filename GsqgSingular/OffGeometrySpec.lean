/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.StripLimit

@[expose] public section

/-! # Separation of derivative supports from later layers -/

noncomputable section
open Set Metric
namespace GsqgSingular.OffCenter

/-- A common neighbourhood size for each fixed prefix. The shapes of
the neighbourhoods covered by the plateaus may vary with time and row. -/
def Separation (S : ℝ) (q : StripLimit.Profile) : Prop :=
  ∀ i : ℕ, ∃ r > 0, r ≤ (1/100:ℝ) ∧
    ∀ n : ℕ, i ≤ n → ∀ t ∈ Icc 0 S, ∀ x : Point, ∀ j ≤ i,
      fderiv ℝ (q n j t) x ≠ 0 →
      ∀ y ∈ closedBall x (4*r), ∀ k : ℕ, i < k → k ≤ n → q n k t y = 0

end GsqgSingular.OffCenter
