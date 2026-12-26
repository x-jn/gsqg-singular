/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripDuty
public import GsqgSingular.CarrierActual

@[expose] public section

/-!
# Uniform residual estimate for any prescribed admissible carrier

The smallness threshold and constants are chosen before fixing the
actual frequency, normalized eigenfunction, interval or lattice.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open GraphLevel.ErrorMode PacketBudget Filter
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000

variable {α ε Ω : ℝ} {p : ℕ} {φ : ℝ → ℝ} {D : coefficientData}

theorem uniform_dynamics (α Ω : ℝ) (b : Band.Bump ε φ) (m : ℕ) (hp : 1 ≤ p)
    (hd : ∀ a, ∀ z ∈ pairs p, 0 ≤ D a z) :
    ∃ C : ℝ, ∀ᶠ L : ℝ in atTop,
      ∀ {ω : ℝ} {f : ℝ → ℂ} {Z : Coeff}
        (s : Solution α ε ω (L^(-40:ℝ)) φ f p Z) (H : Region α ε ω φ),
      Resolves α ε ω (L^(-40:ℝ)) φ →
      Band.SmoothWave ε φ (α-1) ω (L^(-40:ℝ)) f →
      Entries p ε (L^(-40:ℝ)) Z D → ω ≤ Ω →
      ∀ {S : ℝ} {h : 0 ≤ S} {N : ℕ} (hN : 0 < N) {V : Weights (Time.J S)}
        {r : C(Time.J S, ℝ)},
        (∀ t, V.ω t = ω) → (∀ t, V.ρ t ≤ Ω) → (∀ t, V.w t = 1) →
        Grows h (ω*L^(-40:ℝ)) r → (∀ t, |r t| ≤ L^(-78:ℝ)) →
        ‖wave V (first N hN) m s.regular r p‖ ≤ 1/32 →
        Dynamics V hN h m s H r Ω C := by
  obtain ⟨Q,hq⟩ := GraphKernel.signed_profileJet b (m+1)
  refine ⟨waveConstant p m m α Ω Q Ω 1 D,?_⟩
  filter_upwards [PacketBudget.threshold (2 * waveRadius p 1 Ω D),
    wave_threshold p (1*Real.exp Ω) Ω D] with L hL hs
  intro ω f Z s H res hf hsize hΩ S h N hN V r hω hρ hw hg hr hu
  have h₀ := (scale_budget hL.1).2.1.le
  obtain ⟨hi,he,hf'⟩ := marked_defect H hΩ s.regular (B := 1) zero_le_one
    (H.scale.trans hΩ) hp hL.1 hd hs.2 hsize m hq h₀ le_rfl
  exact first_dynamics hN m s H res hf hL.1 hΩ hω hρ hw hg hr hu
    (fun t x _ hy => tail_identity (s.actual_series H hΩ hL.1 hp hf res hd hsize
      hL.2 (hr t) x hy)) hi (he.trans hf')

end GsqgSingular.Carrier.Lift
