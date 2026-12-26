/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialChoiceAt
public import GsqgSingular.FirstProfileFinal
public import GsqgSingular.OrbitWitness

@[expose] public section

/-! # Matching the seed and moving spectral windows -/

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

open PV.Convolution.Growth (Gevrey)
open FirstProfile (bottom threshold)
variable {e R : ℝ} {φ : ℝ → ℝ}

set_option maxHeartbeats 2600000
set_option maxRecDepth 5000

/-- The moving normalizations precede the global band constants.
The common lower bound on the real part may be decreased. -/
def Moving (ha : 1 < α) (hu : α < 2) (h : Band.Bump e φ) (M : ℝ) : Prop :=
  ∀ κ₁ : ℝ, 0 < κ₁ → ∃ κ c₂ C₂ : ℝ, 0 < κ ∧ κ ≤ κ₁ ∧ 0 < c₂ ∧ 0 < C₂ ∧
  ∀ d : WaveBounds, d.good → d.lo = bottom α h → d.hi = threshold α h →
    d.shear = Band.beta (Band.density φ) (α-1) → d.lower ≤ c₂ → C₂ ≤ d.upper →
    ∀ c C τ : ℝ, 0 < c → c ≤ 1 → 1 ≤ C → 0 < τ → τ ≤ 1 →
      singleStrip ha hu d c C τ e κ M φ

theorem compatible (ha : 1 < α) (hu : α < 2)
    (s : Band.Scales (α-1) R e) (h : Band.Bump e φ)
    (hmove : ∀ M : ℝ, 0 ≤ M → Moving ha hu h M) :
    ∃ (d : WaveBounds) (D κ M : ℝ), d.good ∧ 0 < κ ∧ 0 ≤ D ∧
    (∀ c : ℝ, 0 < c → ∀ C : ℝ, ∀ᶠ b : ℝ in atTop,
      ∃ (f : ℝ) (H : ℕ → ℝ), f ∈ Icc d.lo d.hi ∧ Seeds ha hu d b c C e D κ M f φ H) ∧
    (∀ c C τ : ℝ, 0 < c → c ≤ 1 → 1 ≤ C → 0 < τ → τ ≤ 1 →
      singleStrip ha hu d c C τ e κ M φ) := by
  obtain ⟨κ₁,D,c₁,C₁,M,h₁,hD,hc₁,hC₁,hM,hseed⟩ :=
    FirstProfile.first_seeds ha hu s h (FirstProfile.bottom_pos s h) le_rfl le_rfl
  obtain ⟨κ,c₂,C₂,hk,hle,hc₂,hC₂,hstep⟩ := hmove M hM κ₁ h₁
  obtain ⟨v,hv,hL,hU,hB,h₁',h₁'',h₂',h₂''⟩ := bounds s h hc₁ hC₁ hc₂ hC₂
  refine ⟨v,D,κ,M,hv,hk,hD,?_,?_⟩
  · intro c hc C
    filter_upwards [hseed v hv hL hU h₁' h₁'' c hc C] with b hb
    obtain ⟨f,J,hf,_,_,_,hs⟩ := hb
    exact ⟨f,J,by rwa [hL,hU],hs.lower hle⟩
  exact hstep v hv hL hU hB h₂' h₂''

theorem combined (ha : 1 < α) (hu : α < 2)
    (s : Band.Scales (α-1) R e) (h : Band.Bump e φ) (hg : Gevrey univ φ)
    (hmove : ∀ M : ℝ, 0 ≤ M → Moving ha hu h M) :
    ∃ t, StripLimit.SymmetricSingularity α t := by
  obtain ⟨d,D,κ,M,hd,hκ,hD,hs,hn⟩ := compatible ha hu s h hmove
  exact at_band ha hu hd h s hg hκ hD hs hn

/-- This implication isolates the remaining single-stage selection for
one exponent, with a common clock-independent choice of shape. -/
theorem by_moving (ha : 1 < α) (hu : α < 2)
    (hmove : ∀ {R e : ℝ} {φ : ℝ → ℝ}, Band.Scales (α-1) R e →
      ∀ h : Band.Bump e φ, Gevrey univ φ → ∀ M : ℝ, 0 ≤ M → Moving ha hu h M) :
    (∃ t, StripLimit.SymmetricSingularity α t) ∧
    (∀ T : ℝ, 0 < T → WitnessAt α T) ∧ AtExponent α := by
  obtain ⟨_,_,_,s,h,hg⟩ := profile ha hu
  obtain ⟨t,h₀⟩ := combined ha hu s h hg (hmove s h hg)
  obtain ⟨f,hf⟩ := (h₀.witness_at ha hu zero_lt_one).blowup
  exact ⟨⟨t,h₀⟩,fun _ ht => h₀.witness_at ha hu ht,f,1,hf⟩

end GsqgSingular.TrialChoice
