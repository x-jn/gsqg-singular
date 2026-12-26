/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileSeeds

@[expose] public section

/-!
# Nonemptiness of the first trial construction

A common nonempty domain of trials is exhibited at each positive
width. On this domain a spectral seed gives an actual transported
profile for every choice of the finite truncation and the clock.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set Filter FrameChain PacketBudget

variable {α b e c C δ : ℝ} {I : ℕ → ℝ}

theorem trial_nonempty (ha : 1 < α) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hc : c ≤ 1) (hC : 1 ≤ C) (hI : ∀ j, 1 ≤ I j) (b : ℝ) :
    Nonempty (TrialUpdate.Domain α b δ c C I) := by
  choose f hf using TrialUpdate.box_nonempty hδ hd hI b
  have h := LayerScale.lower_le_upper (b := b) (first := δ) (zero_lt_one.trans ha) hc hC
  exact ⟨⟨fun i => ⟨f i,hf i⟩,fun i => ⟨_,left_mem_Icc.mpr (h i)⟩⟩⟩

theorem seed_witness {f κ D M : ℝ} {v : WaveBounds} {φ : ℝ → ℝ} {J : ℕ → ℝ}
    {ha : 1 < α} {hu : α < 2}
    (h : TrialChoice.Seeds ha hu v b c C e D κ M f φ J)
    (hp : 0 < width α (Scales.L b 0) f) (hd : width α (Scales.L b 0) f ≤ 1)
    (hc : c ≤ 1) (hC : 1 ≤ C) (hI : ∀ j, 1 ≤ I j) (B : ℝ) (n : ℕ) :
    ∃ (x : Choice.Input α b f c C I) (g : Path),
      State α b (width α (Scales.L b 0) f) f (1/16) M v J
        (TrialYoung.initialData ha hu.le B n (1/16) x) g ∧
      TrialChoice.spectral ha hu B e D κ φ n x f g := by
  obtain ⟨x⟩ := trial_nonempty ha hp hd hc hC hI b
  obtain ⟨g,Q,hg⟩ := h I B n
  exact ⟨x,g x,Q.state x,hg x⟩

end GsqgSingular.FirstProfile
