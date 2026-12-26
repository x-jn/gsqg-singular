/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileTrial
public import GsqgSingular.TrialChoiceSpectral

@[expose] public section

/-!
# The spectral seed for every trial window

This is the handoff to the finite observed rows. The cap of the
initial jets is chosen before enlarging the domain of trial profiles.
The nonlinear selection in the last implication is still an input.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set Filter FrameChain PacketBudget Scales

variable {α e R κ f b c C U M B lo hi : ℝ} {φ : ℝ → ℝ} {h : Band.Bump e φ}
  {p n : ℕ} {d : coefficientData} {u : ℝ → ℂ} {Z : Carrier.Coeff} {v : WaveBounds}
  {I J K : ℕ → ℝ}

set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1800000

namespace Choice

variable {a : Choice α R (L b 0) κ h p d f u Z}
  {s : Band.Scales (α-1) R e} {hL : 2 ≤ L b 0}

theorem Produced.spectral (H : a.Produced s c C U M v K J I B n) :
    let δ := width α (L b 0) f
    let D := priceAt (plane a.period.ha a.period.hb s h) (sizePrice U d)
    ∃ g : Input α b f c C I → Path,
      Assignment α b δ f (1/16) M v J
        (TrialYoung.initialData a.period.ha a.period.hb.le B n (1/16)) g ∧
      ∀ x, TrialChoice.spectral (b := b) (first := δ) (c := c) (C := C) (K := I)
        a.period.ha a.period.hb B e D κ φ n x f (g x) := by
  obtain ⟨g,hg,Y,_,hz⟩ := H
  refine ⟨g,hg,fun x => ?_⟩
  obtain ⟨h₀,hP,hδ,hY,hf,hk⟩ := hz x
  exact ⟨height α (L b 0) f,a.period.pos,(L b 0)^(-40:ℝ),2^5,u,Y x,
    selectedTrace α f U (L b 0) 5 p d K,h₀,hP,hδ,hY,hf,hk⟩

theorem seeds_of_produced (H : ∀ (I : ℕ → ℝ) (B : ℝ) (n : ℕ),
    a.Produced s c C U M v K J I B n) :
    TrialChoice.Seeds a.period.ha a.period.hb v b c C e
      (priceAt (plane a.period.ha a.period.hb s h) (sizePrice U d)) κ M f φ J := by
  intro I B n
  exact (H I B n).spectral

end Choice

theorem seeds_of_corrections (ha : 1 < α) (hu : α < 2)
    (s : Band.Scales (α-1) R e) (h : Band.Bump e φ) (hp : 1 ≤ p)
    (hl : 0 < lo) (hl' : lo ≤ bottom α h) (hh' : threshold α h ≤ hi)
    (solve : ∀ d : coefficientData, (∀ i, ∀ j ∈ Carrier.pairs p, 0 ≤ d i j) →
      ∀ c : ℝ, 0 < c → ∀ C : ℝ, ∃ K : ℕ → ℝ, ∀ᶠ b : ℝ in atTop,
      ∀ {κ f : ℝ} {u : ℝ → ℂ} {Z : Carrier.Coeff}
      (a : Choice α R (L b 0) κ h p d f u Z) (hL : 2 ≤ L b 0)
      (F : a.torus (a.scale s hL).W s) (I : ℕ → ℝ) (B : ℝ) (n : ℕ)
      (g : Choice.Input α b f c C I → a.FieldAt s hL → a.FieldAt s hL),
      a.Exterior s hL I B n g → ∃ z, a.Correction s hL F K g z) :
    ∃ κ D c₁ C₁ M : ℝ, 0 < κ ∧ 0 ≤ D ∧ 0 < c₁ ∧ 0 < C₁ ∧ 0 ≤ M ∧
    ∀ v : WaveBounds, v.good → v.lo = lo → v.hi = hi → v.lower ≤ c₁ → C₁ ≤ v.upper →
    ∀ c : ℝ, 0 < c → ∀ C : ℝ, ∀ᶠ b : ℝ in atTop,
      ∃ (f : ℝ) (J : ℕ → ℝ), f ∈ Icc (bottom α h) (threshold α h) ∧
        0 < width α (L b 0) f ∧ width α (L b 0) f ≤ 1 ∧ (∀ j, 0 ≤ J j) ∧
        TrialChoice.Seeds ha hu v b c C e D κ M f φ J := by
  let U := max 1 hi
  obtain ⟨κ,d,hκ,hd,c₁,C₁,M,hl₁,hu₁,hM,H⟩ := first_trial ha hu s h hp hl hl' hh'
  let D := priceAt (plane ha hu s h) (sizePrice U d)
  have hD : 0 ≤ D := by
    have hn := zero_le_one.trans (sizePrice_ge U d)
    exact hn.trans (priceAt_ge (plane ha hu s h) hn)
  refine ⟨κ,D,c₁,C₁,M,hκ,hD,hl₁,hu₁,hM,?_⟩
  intro v hv hv₁ hv₂ hv₃ hv₄ c hc C
  obtain ⟨K,hK⟩ := solve d hd c hc C
  filter_upwards [H v hv hv₁ hv₂ hv₃ hv₄ c hc C,hK] with b hb hs
  obtain ⟨hL,_,_,f,u,Z,a,⟨F⟩,hsel⟩ := hb
  obtain ⟨J,hJ,hout⟩ := hsel K
  refine ⟨f,J,a.band,a.period.hd,a.small,hJ,?_⟩
  apply Choice.seeds_of_produced (a := a) (s := s) (K := K) (U := U)
  intro I B n
  obtain ⟨g,hg,hz⟩ := hout F I B n
  obtain ⟨z,hsol⟩ := hs a hL F I B n g hg
  exact hz z hsol

end GsqgSingular.FirstProfile
