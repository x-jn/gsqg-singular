/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileSeeds
public import GsqgSingular.FirstGraphFinal

@[expose] public section

/-!
# The selected first strip in every finite trial

The separation constants, spectral floor and uniform fifth-order bound
precede the large scale. The carrier frequency and all initial
derivative caps then precede the trial window, time threshold and
number of younger strips.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set Filter FrameChain PacketBudget Scales

variable {α e R : ℝ} {φ : ℝ → ℝ}

set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1800000

theorem first_seeds (ha : 1 < α) (hu : α < 2)
    (s : Band.Scales (α-1) R e) (h : Band.Bump e φ) {lo hi : ℝ}
    (hl : 0 < lo) (hl' : lo ≤ bottom α h) (hh' : threshold α h ≤ hi) :
    ∃ κ D c₁ C₁ M : ℝ, 0 < κ ∧ 0 ≤ D ∧ 0 < c₁ ∧ 0 < C₁ ∧ 0 ≤ M ∧
    ∀ v : WaveBounds, v.good → v.lo = lo → v.hi = hi → v.lower ≤ c₁ → C₁ ≤ v.upper →
    ∀ c : ℝ, 0 < c → ∀ C : ℝ, ∀ᶠ b : ℝ in atTop,
      ∃ (f : ℝ) (J : ℕ → ℝ), f ∈ Icc (bottom α h) (threshold α h) ∧
        0 < width α (L b 0) f ∧ width α (L b 0) f ≤ 1 ∧ (∀ j, 0 ≤ J j) ∧
        TrialChoice.Seeds ha hu v b c C e D κ M f φ J := by
  let p := PacketBudget.degree (ballPower α 5)
  have hp : 1 ≤ p := Nat.le_trans (by decide : 1 ≤ 2) (degree_ge _)
  apply seeds_of_corrections ha hu s h hp hl hl' hh'
  intro d hd c hc C
  exact FirstGraph.first_correction ha hu s h (le_refl p) d hd hc C

end GsqgSingular.FirstProfile
