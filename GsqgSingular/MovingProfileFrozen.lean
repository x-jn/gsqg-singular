/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialChoiceProgram

@[expose] public section

/-! # The wave coefficients at the physical frequency -/

noncomputable section
open Set MeasureTheory
namespace GsqgSingular.MovingProfile

open Propagator LateGraph
open Band (density)
open TrialChoice (Program)
open StripTimes (nextScale)

variable {α e R l c₀ η K κ f : ℝ}
  {φ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]
  {w : StripProfile α e φ} {σ : Band.Scales (α-1) R e}
  {J : ℕ → ℝ} {Z : Program w σ c₀ η J}

theorem frozen_profile (W : Z.Cell l) (he : f = W.l) (hK : J 1 ≤ K) (hκ : κ ≤ η) :
    Band.SmoothWave e φ (α-1) f (nextScale l ^ (-40:ℝ)) W.f ∧
    Band.JetBound e W.f 1 K ∧
    (∀ x ∈ Band.I e, κ ≤ (W.f x).re) ∧
    f ∈ Icc (tunedRange w σ).lo (tunedRange w σ).hi := by
  rw [he]
  obtain ⟨hw,hj,hpos⟩ := Z.wave_data W hκ hK
  exact ⟨hw,hj,hpos,W.freq⟩

end GsqgSingular.MovingProfile
end
