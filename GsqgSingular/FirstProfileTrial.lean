/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileTrialOutput

@[expose] public section

/-!
# The first trial, up to the nonlinear correction

The carrier, physical cell, analytic exterior and response exist
at the same scale. The only conditional conclusion below is the
last implication from a selected correction to the physical strip.
No time-zero jet bound is imposed on the choice of the large scale.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set Filter FrameChain PacketBudget
open Carrier.Lift (tailCost)

variable {α e R lo hi : ℝ} {φ : ℝ → ℝ} {p : ℕ}

set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2000000

theorem first_trial (ha : 1 < α) (hu : α < 2) (s : Band.Scales (α-1) R e)
    (h : Band.Bump e φ) (hp : 1 ≤ p)
    (hl : 0 < lo) (hl' : lo ≤ bottom α h) (hh' : threshold α h ≤ hi) :
    let U := max 1 hi
    ∃ (κ : ℝ) (d : coefficientData), 0 < κ ∧ (∀ i, ∀ z ∈ Carrier.pairs p, 0 ≤ d i z) ∧
    ∃ c₁ C₁ M : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ 0 ≤ M ∧
    ∀ v : WaveBounds, v.good → v.lo = lo → v.hi = hi → v.lower ≤ c₁ → C₁ ≤ v.upper →
    ∀ c : ℝ, 0 < c → ∀ C : ℝ, ∀ᶠ b : ℝ in atTop,
      let L := Scales.L b 0
      ∃ hL : 2 ≤ L, sizePrice U d * FirstStretch.freq L ≤ 1/32 ∧
      tailCost U U p d 5 + (1+U)^5 ≤ L ∧
      ∃ f u Z, ∃ a : Choice α R L κ h p d f u Z,
      Nonempty (a.torus (a.scale s hL).W s) ∧
      ∀ K : ℕ → ℝ, ∃ J : ℕ → ℝ, (∀ i, 0 ≤ J i) ∧
      ∀ (F : a.torus (a.scale s hL).W s) (I : ℕ → ℝ) (B : ℝ) (n : ℕ),
      ∃ g : Choice.Input α b f c C I → a.FieldAt s hL → a.FieldAt s hL,
        a.Exterior s hL I B n g ∧
        ∀ z, a.Correction s hL F K g z → a.Produced s c C U M v K J I B n := by
  intro U
  obtain ⟨κ,d,hκ,hd,c₁,C₁,M,hl₁,hu₁,hM,h₀⟩ :=
    prepare.{0} ha hu s h hp (by norm_num : (0:ℝ) < 1/16) hl hl' hh'
  refine ⟨κ,d,hκ,hd,c₁,C₁,M,hl₁,hu₁,hM,?_⟩
  intro v hv hv₁ hv₂ hv₃ hv₄ c hc C
  filter_upwards [h₀ v hv hv₁ hv₂ hv₃ hv₄,source_small ha hc,
    trial_exterior ha hu s h hc C] with b Hb hext H
  obtain ⟨hL,hs,ht,f,u,Z,a,htransfer⟩ := Hb
  refine ⟨hL,hs,ht,f,u,Z,a,a.response_exists s hL,?_⟩
  intro K
  obtain ⟨J,hJ,hout⟩ := a.trial_output s hL (le_max_left 1 hi)
    (hh'.trans (le_max_right 1 hi)) hp hd hs ht hext htransfer C K
  refine ⟨J,hJ,?_⟩
  intro F I B n
  obtain ⟨g,hg⟩ := H a hL I B n
  exact ⟨g,hg,hout F I B n g hg⟩

end GsqgSingular.FirstProfile
