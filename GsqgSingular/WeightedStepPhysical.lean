/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepSliceBound
public import GsqgSingular.WeightedStepSliceLimit
public import GsqgSingular.WeightedStepSourceMass
public import GsqgSingular.WeightedStepTraits

@[expose] public section

/-!
# Physical consequences of the weighted lattice inverse

All derivatives below refer to the physical graph reconstructed from
the selected response. Its initial smoothness is a fixed-scale result.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set Filter MeasureTheory Propagator Hyperplane Horizontal.VerticalJet
open Horizontal (value)
open Horizontal.Capped (Grid)
open Band (density Scales)
open scoped ContDiff Topology

variable {α ε R s δ L P f Q S H D C K : ℝ} {φ : ℝ → ℝ} {M a b b₀ c : ℕ}
    {w : StripProfile α ε φ} {σ : Scales (α-1) R ε}
    {G : Grid} {F : Family ε M s} {N : ℤ → Course ε M s}

theorem MassEstimate.physical (h : MassEstimate w σ G K F N L P f Q S H D C b₀ c)
    (hd : DiscardScale L P f Q S H s D)
    (hab : a+b ≤ M) (t : Icc (-(Q^2)) 0) (x : ℝ) {y : ℝ} (hy : y ∈ domain ε) :
    |partialSlice G (atClock (latticePath G K F N (-(Q^2))) t) a b x y| ≤
      movingJ α L Q H S c b t * (C * sourceNorm w K L P f Q S H D b₀ c G N) := by
  have hQ := zero_lt_two.trans_le hd.scale
  have hp := zero_lt_one.trans_le hd.divisor
  have hj := (moving_weights α S b₀ c hd.large hQ hd.growth).2.2.2 b t
  exact (partial_moving w σ G K F N b₀ c hd.large hQ hd.growth hd.frequency hp
    hd.duration (hd.start.1.trans hd.start.2) hab t x hy).trans
    (mul_le_mul_of_nonneg_left h.2 hj.le)

variable [IsProbabilityMeasure (density φ)]
    {T : Schedule s 0 δ}
    {U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)} {Y : ℝ → Graph (density φ)}

theorem SelectedAt.initial (h : SelectedAt w σ T U Y L f S F) (G : Grid) (K : ℝ)
    (N : ℤ → Course ε M s) (hs : s ≤ 0)
    (hn : ∀ j, N (-j) = barPath (N j)) (hev : ∀ j, EvenPotential (N j)) :
    let A := startCoeffs (projected G K F N)
    let Z := slice G A
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => (Z z.1 z.2).re) (univ ×ˢ domain ε) ∧
    (∀ x y, ((Z x y).re:ℂ) = Z x y) ∧
    (∀ x y, Z (x+G.period) y = Z x y) ∧
    (∀ x, ∀ y ∈ domain ε, Z (-x) (-y) = -Z x y) ∧
    (∀ y, (∫ x in G.cell, Z x y) = 0) ∧
    (∀ j y, (∫ x in G.cell, Horizontal.Capped.phase G (-j) x * Z x y) =
      (G.period:ℂ) * value 0 (A j) y) := by
  have hh := boundary_regular w G ((labels G K).indicator N) hs
    (selected_smooth w σ h.2.1 h.2.2.1 h.2.2.2) h.high h.2.2.1 (h.odd hs) h.2.2.2
    (trim_hermitian G N K hn) (trim_even G N K hev)
  rw [boundary_projected G N K (h.map_sub hs)] at hh
  exact hh

end GsqgSingular.WeightedStep

