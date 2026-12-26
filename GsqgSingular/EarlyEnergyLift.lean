/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyTable
public import GsqgSingular.LateProfileSheet
public import GsqgSingular.TrialChoiceWaves
public import GsqgSingular.CarrierStripModes

@[expose] public section

/-!
# Reading the frozen principal and harmonic paths at the joining time

The principal path is projected to the iteration's working order.
The higher harmonics are evaluated at the left endpoint of the moving
clock, including its actual amplitude there.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.EarlyEnergy.Stream.Joining
open Horizontal Horizontal.VerticalJet Horizontal.Capped Propagator
open Hyperplane WeightedStep LateGraph StripTimes
open Band (Scales density)
open Carrier.Principal (primitive down InTime)
open Carrier.Lift.Allowance (shellPath shellPath_observe)
open PacketBudget (cap coefficientData)

variable {α e R E l B ρ c₀ η K H C : ℝ} {φ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]
  {m b d M i p : ℕ} {w : StripProfile α e φ} {σ : Scales (α-1) R e}
  {J : ℕ → ℝ} {T : coefficientData} {C₂ C₁ CQ : ℕ → ℕ → ℝ}

theorem Leading.of_frozen
    (fr : TrialChoice.Frozen w σ p M m b d E B ρ c₀ η K J T C₂ C₁ CQ (nextScale l))
    (D : Motion (nextScale l) E) (hD : D.f = fr.l)
    {g : FullGraph (density φ)} {r₀ : ℝ} {X : ℝ → FullGraph (density φ)}
    (hX : D.schedule.GraphPrincipal σ w.bump.profile zero_le_one
      (principalProjection fr.x fr.y) (modeTerminal fr.x fr.y) g r₀ X)
    {U : Course e M D.s} (hu : ∀ t, w.embed M (U t) = X t)
    (hi : InTime (D.clock α b d) i fr.u U) (hl : 0+m ≤ M) (H C : ℝ) :
    let P := D.clock α b d
    Leading w σ m b d M i D H C (Horizontal.Capped.field
      (primitive (grid H l) (ENNReal.ofReal (cap C l)) P.W w.width w.thin
        (down hl U)) P.left) := by
  have ht := fr.tuned
  have hm := fr.mode
  rw [← hD] at ht hm
  exact ⟨ht,fr.x,fr.y,fr.unit,hm,g,r₀,X,hX,U,fr.u,hl,hu,hi,
    LateProfile.Lattice.realizes_field _ _⟩

theorem lift {Z : Carrier.Coeff} (P : Moving) (G : Grid) (K : ℝ) (m p : ℕ)
    (hZ : ∀ j k, Carrier.Regular e (Z j k)) :
    ∀ j ∈ Finset.Icc 2 p, ∀ x, ∀ y : domain e,
      YoungStrip.eval G (ENNReal.ofReal K) P.W m x P.left y (shellPath P G K m hZ j) =
        (P.r P.a : ℂ)^j * Carrier.synth Z j x y := by
  intro j _ x y
  exact shellPath_observe P G K m hZ j P.left x y

end GsqgSingular.EarlyEnergy.Stream.Joining
