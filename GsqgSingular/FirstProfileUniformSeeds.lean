/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileUniformPrice
public import GsqgSingular.FirstProfileFinal

@[expose] public section

/-!
# One smooth first window for all sufficiently large scales

Here the cap of every scaled initial derivative precedes the choice
of the large scale. It still depends on the fixed exponent and carrier.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set Filter FrameChain PacketBudget Scales

variable {α e R : ℝ} {φ : ℝ → ℝ}

set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1800000

theorem uniform_seeds (ha : 1 < α) (hu : α < 2)
    (s : Band.Scales (α-1) R e) (h : Band.Bump e φ) {lo hi : ℝ}
    (hl : 0 < lo) (hl' : lo ≤ bottom α h) (hh' : threshold α h ≤ hi) :
    ∃ κ D c₁ C₁ M : ℝ, 0 < κ ∧ 0 ≤ D ∧ 0 < c₁ ∧ 0 < C₁ ∧ 0 ≤ M ∧
    ∀ v : WaveBounds, v.good → v.lo = lo → v.hi = hi → v.lower ≤ c₁ → C₁ ≤ v.upper →
    ∀ c : ℝ, 0 < c → ∀ C : ℝ,
    ∃ J : ℕ → ℝ, (∀ i, 0 ≤ J i) ∧ ∀ᶠ b : ℝ in atTop,
      ∃ f ∈ Icc (bottom α h) (threshold α h),
        0 < width α (L b 0) f ∧ width α (L b 0) f ≤ 1 ∧
        TrialChoice.Seeds ha hu v b c C e D κ M f φ J := by
  let p := PacketBudget.degree (ballPower α 5)
  have hp : 1 ≤ p := Nat.le_trans (by decide : 1 ≤ 2) (degree_ge _)
  let U := max 1 hi
  obtain ⟨κ,d,hκ,hd,c₁,C₁,M,hl₁,hu₁,hM,H⟩ := first_trial ha hu s h hp hl hl' hh'
  let D := priceAt (plane ha hu s h) (sizePrice U d)
  have hD : 0 ≤ D := by
    have hn := zero_le_one.trans (sizePrice_ge U d)
    exact hn.trans (priceAt_ge (plane ha hu s h) hn)
  refine ⟨κ,D,c₁,C₁,M,hκ,hD,hl₁,hu₁,hM,?_⟩
  intro v hv hv₁ hv₂ hv₃ hv₄ c hc C
  obtain ⟨K,hK⟩ := FirstGraph.first_correction ha hu s h (le_refl p) d hd hc C
  obtain ⟨J,hJ,hcontrol⟩ := start_control s h (zero_lt_one.trans_le (le_max_left 1 hi)) p d K
  refine ⟨J,hJ,?_⟩
  filter_upwards [H v hv hv₁ hv₂ hv₃ hv₄ c hc C,hK] with b hb hs
  obtain ⟨hL,_,_,f,u,Z,a,⟨F⟩,hsel⟩ := hb
  obtain ⟨J₀,_,hout⟩ := hsel K
  refine ⟨f,a.band,a.period.hd,a.small,?_⟩
  apply Choice.seeds_of_produced (a := a) (s := s) (K := K) (U := U)
  intro I B n
  obtain ⟨g,hg,hz⟩ := hout F I B n
  obtain ⟨z,hsol⟩ := hs a hL F I B n g hg
  exact (hz z hsol).controlled (one_le_two.trans hL)
    (hh'.trans (le_max_right 1 hi)) hJ hcontrol

end GsqgSingular.FirstProfile
