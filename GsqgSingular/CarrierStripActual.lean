/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripAssembly
public import GsqgSingular.CarrierStripWindow
public import GsqgSingular.CarrierPrincipalMotion
public import GsqgSingular.CarrierPrescribed

@[expose] public section

/-!
# Application to the selected moving interval

The clock, frequencies and amplitudes here are those of the moving
problem. The estimate concerns the homogeneous waves and the frozen
cutoff value. Spatial cutoff commutators are separate.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open LateGraph PacketBudget Filter
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

set_option synthInstance.maxSize 512
set_option maxHeartbeats 2000000

namespace Allowance
variable {α ε Ω β B B' : ℝ} {m p : ℕ} {Z : Coeff} {φ : ℝ → ℝ}
    {f : ℝ → ℂ} {D : coefficientData}

theorem on_motion (α Ω β : ℝ) (w : Band.Bump ε φ) (m : ℕ)
    (hd : ∀ a, ∀ z ∈ pairs (PacketBudget.degree β), 0 ≤ D a z)
    (hB : 0 ≤ B) (hB' : 0 ≤ B') :
    ∃ C C₂ C₃ : ℝ, 0 ≤ C ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
      ∀ᶠ L : ℝ in atTop,
      ∀ {E : ℝ} (A : Motion L E) (b c : ℕ),
      ∀ {R ρ B₀ d : ℝ} {C₁ C₄ CQ : ℕ → ℕ → ℝ} {f : ℝ → ℂ} {Z : Coeff},
        WaveAt α ε R ρ B₀ L Ω d φ w (PacketBudget.degree β) D C₁ C₄ CQ A.f f Z →
        ∃ (s : Solution α ε A.f (L^(-40:ℝ)) φ f (PacketBudget.degree β) Z)
          (H : Region α ε A.f φ),
        ∀ (G : Capped.Grid) (K : ℝ),
          let P := A.clock α b c
          FiniteShells P G K m B s H C C₂ C₃ ∧
            ∀ (hK : 0 ≤ K) (Δ : ℝ) {d' : ℝ}, CutBound G Δ 0 m K P.base B' d' →
              FrozenOutput P G K m hK Δ s H (L^(-3*β)) := by
  have hp : 1 ≤ PacketBudget.degree β := Nat.le_trans (by decide : 1 ≤ 2) (degree_ge β)
  obtain ⟨C,C₂,C₃,hC,h₂,h₃,hf⟩ := finite_shells α Ω w m hp hd hB
  refine ⟨C,C₂,C₃,hC,h₂,h₃,?_⟩
  filter_upwards [frozen_output α Ω β w m hd hB'] with L ho
  intro E A b c R ρ B₀ d C₁ C₄ CQ f Z h
  obtain ⟨H,_,hΩ,_,_,_,hw,_,res,s,hc,_⟩ := h
  refine ⟨s,H,?_⟩
  intro G K P
  have hr : P.r₀ ≤ P.L^(-78:ℝ) := (Principal.terminal A b c α).le
  have hh : P.h = P.f * P.L^(-40:ℝ) :=
    (Hyperplane.growth_eq A.f L).trans (congrArg (A.f * ·) (scale_mu A.positive))
  exact ⟨hf P hΩ hr hh s H res hw hc G K,fun hK Δ _ hb =>
    ho P rfl hΩ hr s H res hw hc G K hK Δ hb⟩

end Allowance
end GsqgSingular.Carrier.Lift
