module

public import GsqgSingular.PropagatorPhysicalTail
public import GsqgSingular.LateGraphMotion

@[expose] public section

/-! # The discarded potential along an actual moving clock -/

noncomputable section
namespace GsqgSingular.Propagator

open Set Filter Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateGraph (Motion observation)
open Hyperplane (scaleQ scaleQ_large scaleQ_tendsto)
open FirstScale (growth duration)

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000

variable {ε α R : ℝ} {φ : ℝ → ℝ}
    (w : StripProfile α ε φ) (σ : Band.Scales (α-1) R ε)

theorem motion_discard :
    ∀ᶠ L : ℝ in atTop, ∀ {E : ℝ} (A : Motion L E) (b c : ℕ)
      {G : Grid} {M : ℕ} {K : ℝ}, 0 ≤ K →
      ∀ u : (A.clock α b c).Paths G K (domain ε) M,
        let Q := scaleQ L
        let P := A.clock α b c
        let Y := P.Y (observation w σ M) u
        Y = sourceNorm w K L 1 A.f Q (duration A.c₀ A.f L) (growth A.f L) P.D b c G (coeff u) ∧
        Summable (tailMass G K (coeff u)) ∧
        (∑' j, tailMass G K (coeff u) j) ≤
          Q^(discardPower α M b c) * Real.exp (-(baseRadius A.f 1 / 2 * K)) * Y := by
  filter_upwards [scaleQ_large 1,scaleQ_tendsto.eventually_ge_atTop 2] with L hL hQ
  rw [pow_one] at hL
  intro E A b c G M K hK u Q P Y
  have H : DiscardScale L 1 A.f Q (duration A.c₀ A.f L) (growth A.f L) A.s P.D :=
    ⟨A.large,hQ,hL,le_rfl,P.source,A.freq,A.time_pos,A.growth_pos.le,A.start,A.early.le⟩
  exact ⟨physical_price (b := b) (c := c) w σ H hK u A.early,
    physical_discard (b := b) (c := c) w σ H hK u⟩

end GsqgSingular.Propagator
