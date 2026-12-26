/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialChoicePrefix

@[expose] public section

/-! # The spectral rule for the first trial -/

noncomputable section
open Set Filter
open scoped ContDiff
namespace GsqgSingular.TrialChoice
open Scales FrameChain SmoothStability StripMollify TrialInitial Causal.Observed
open TrialUpdate (Domain Entry box phased agrees)

variable {α b first c C τ c₀ m A B M : ℝ} {n : ℕ} {d : WaveBounds}
  {K H J : ℕ → ℝ} {ha : 1 < α} {hu : α < 2}
  {s : Domain α b first c C K → ℝ → Path → Prop}
  {r : ℕ → Domain α b first c C K → Stage b → ℝ → Path → Prop}
  {o : ℕ → Entry (Domain α b first c C K) b} {x : Domain α b first c C K}
  {g : Path} {W : ℕ → Path}

open FirstProfile (scalar GraphData)
open GraphLevel (signedDensity Event)
open FirstScale (waveCount)

variable {e D κ U β S : ℝ} {φ : ℝ → ℝ}

/-- Frequency and orientation are part of the graph used to build the
first profile. No hypothesis concerns the resulting transported scalar. -/
def spectral (ha : 1 < α) (hu : α < 2) (B e D κ : ℝ) (φ : ℝ → ℝ)
    (n : ℕ) (x : Domain α b first c C K) (f : ℝ) (g : Path) : Prop :=
  let N := waveCount α (L b 0)
  ∃ (P : ℝ) (hP : 0 < P) (μ E : ℝ) (u : ℝ → ℂ) (Z : Event → ℝ) (J : ℕ → ℝ),
    g = scalar hP (T b) f first (signedDensity φ) Z ∧
    f*P = 2*Real.pi*N ∧ first = f/(N:ℝ) ∧
    GraphData α (L b 0) P first f e D E N J φ u
      (TrialYoung.initialData ha hu.le B n (1/16) x) Z ∧
    Band.SmoothWave e φ (α-1) f μ u ∧ ∀ y ∈ Band.I e, κ ≤ (u y).re

theorem spectral.lower {κ' f : ℝ}
    (h : spectral ha hu B e D κ φ n x f g) (hk : κ' ≤ κ) :
    spectral ha hu B e D κ' φ n x f g := by
  obtain ⟨P,hP,μ,E,u,Z,K,hg,hf,hδ,G,hs,hκ⟩ := h
  exact ⟨P,hP,μ,E,u,Z,K,hg,hf,hδ,G,hs,fun y hy => hk.trans (hκ y hy)⟩

theorem spectral.width {f : ℝ} (h : spectral ha hu B e D κ φ n x f g) :
    first = f / (waveCount α (L b 0):ℝ) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hf,_⟩ := h
  exact hf

/-- The same first frequency and cap work for every larger common
window, every finite row length and every clock. -/
def Seeds (ha : 1 < α) (hu : α < 2) (d : WaveBounds) (b c C e D κ M f : ℝ)
    (φ : ℝ → ℝ) (H : ℕ → ℝ) : Prop :=
  let δ := f / (waveCount α (L b 0) : ℝ)
  ∀ (K : ℕ → ℝ) (B : ℝ) (n : ℕ),
    ∃ g : Domain α b δ c C K → Path,
      FirstProfile.Assignment α b δ f (1/16) M d H
        (fun x => TrialYoung.initialData ha hu.le B n (1/16) x) g ∧
      ∀ x, spectral ha hu B e D κ φ n x f (g x)

theorem Seeds.lower {κ' f : ℝ}
    (h : Seeds ha hu d b c C e D κ M f φ H) (hk : κ' ≤ κ) :
    Seeds ha hu d b c C e D κ' M f φ H := by
  intro I B n
  obtain ⟨g,hg,hs⟩ := h I B n
  exact ⟨g,hg,fun x => (hs x).lower hk⟩

end GsqgSingular.TrialChoice
