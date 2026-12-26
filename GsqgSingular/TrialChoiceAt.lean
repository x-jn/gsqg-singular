/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialChoiceSchedule
public import GsqgSingular.TrialChoiceAssembled

@[expose] public section

/-! # Reduction of the lifespan theorem to a uniform single moving selection -/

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
open TrialUpdate (packetRate)
open FirstScale (waveCount)
variable {e D R κ : ℝ} {φ : ℝ → ℝ}

set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

/-- The order-eight power, the truncation order and the two sequences
are chosen before b. The data cap is allowed to depend on b but is
independent of B and the row length. -/
def singleStrip (ha : 1 < α) (hu : α < 2) (d : WaveBounds)
    (c C τ e κ M : ℝ) (φ : ℝ → ℝ) :=
  ∃ (β A U : ℝ) (l : ℕ) (J R : ℕ → ℝ),
    493 ≤ β ∧ 1 ≤ A ∧ M ≤ 2*A ∧ 0 ≤ U ∧ β+6 ≤ l ∧
    ∀ᶠ b : ℝ in atTop, laws d α b c C τ (packetRate α c) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → L b 0 ^ (-price α) ≤ δ^α →
      ∀ (K : ℕ → ℝ), (∀ i, 1 ≤ K i) → ∀ (n : ℕ) (B : ℝ), 0 < B → ∀ i < n,
        Selects (b := b) (first := δ) (c := c) (C := C) (K := K) d τ (packetRate α c)
          A J R (rule ha hu B e U κ (packetRate α c) (budget d (packetRate α c) C) β φ n l) i
theorem at_band (ha : 1 < α) (hu : α < 2) (hd : d.good)
    (hp : Band.Bump e φ) (s : Band.Scales (α-1) R e) (hg : Gevrey univ φ)
    (hκ : 0 < κ) (hD : 0 ≤ D)
    (hseed : ∀ c : ℝ, 0 < c → ∀ C : ℝ, ∀ᶠ b : ℝ in atTop,
      ∃ (f : ℝ) (H : ℕ → ℝ), f ∈ Icc d.lo d.hi ∧ Seeds ha hu d b c C e D κ M f φ H)
    (hnext : ∀ c C τ : ℝ, 0 < c → c ≤ 1 → 1 ≤ C → 0 < τ → τ ≤ 1 →
      singleStrip ha hu d c C τ e κ M φ) :
    ∃ t, StripLimit.SymmetricSingularity α t := by
  obtain ⟨c,C,hc,hc',hC,_,hbase⟩ := StripLimit.finite_reduction ha hu hd
  obtain ⟨τ,ht,hw,ht',h₀,h₀',_⟩ := clocks ha hc hd
  obtain ⟨β,A,U,l,J,R',hβ,hA,hM,hU,hl,hsel⟩ := hnext c C τ hc hc' hC ht ht'
  obtain ⟨k₀,_,hr⟩ := assembled_models ha hu hd hc hC hA ht ht' h₀ h₀' s.pos s.thin hp hg hκ hD hU
  have hcommon := hr (le_max_left k₀ (2*C)) (le_max_right k₀ (2*C)) hβ hl J
  obtain ⟨b,⟨hb,_,hlaws,hout⟩,hfix,⟨f,H,hf,hs⟩,hmove,hwidth⟩ :=
    ((hbase τ ht hw).and (hcommon.and ((hseed c hc C).and
      (hsel.and (seed_width ha hu hd))))).exists
  let δ := f / (waveCount α (L b 0) : ℝ)
  obtain ⟨hδ,hδ',hfloor⟩ := hwidth f hf
  obtain ⟨K,hK,hH,hcap⟩ := common_cap (by linarith : 0 < b) l H J R'
  have hmodels := hfix (f := f) hlaws hδ hδ' hfloor hM hK hH hcap hs
    (hmove hlaws δ hδ hδ' hfloor K hK)
  exact ⟨_,hout δ (β+1+3) (1/2) K hδ hδ' hK (by linarith) (by norm_num) hmodels.2⟩

end GsqgSingular.TrialChoice
