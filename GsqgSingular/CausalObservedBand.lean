/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedModelsClose
public import GsqgSingular.CausalObservedScaled
public import GsqgSingular.TrialChoiceAt

@[expose] public section

/-!
# A reduction of the tangent conclusions to one moving strip

Use precisely the single-stage selection in TrialChoice. The log of
the initial scale is still free after all the constants have been
chosen. Each conclusion concerns one genuine maximal solution.
-/

noncomputable section
open Set Filter
namespace GsqgSingular.Causal.Observed.Diagonal

open Scales FrameChain TrialInitial TrialChoice
open PV.Convolution.Growth (Gevrey)
open FirstScale (waveCount)
open TrialUpdate (packetRate)

variable {α e D R κ M : ℝ} {d : WaveBounds} {φ : ℝ → ℝ}

set_option maxHeartbeats 2600000
set_option maxRecDepth 6000

theorem from_band (ha : 1 < α) (hu : α < 2) (hd : d.good)
    (hp : Band.Bump e φ) (s : Band.Scales (α-1) R e) (hg : Gevrey univ φ)
    (hκ : 0 < κ) (hD : 0 ≤ D)
    (hseed : ∀ c : ℝ, 0 < c → ∀ C : ℝ, ∀ᶠ b : ℝ in atTop,
      ∃ (f : ℝ) (H : ℕ → ℝ), f ∈ Icc d.lo d.hi ∧ Seeds ha hu d b c C e D κ M f φ H)
    (hnext : ∀ c C τ : ℝ, 0 < c → c ≤ 1 → 1 ≤ C → 0 < τ → τ ≤ 1 →
      singleStrip ha hu d c C τ e κ M φ) :
    ∀ᶠ b : ℝ in atTop, Selected α b := by
  obtain ⟨c,C,hc,hc',hC,hbase⟩ := TrialUpdate.common_scales ha hu hd
  obtain ⟨τ,ht,hw,ht',h₀,h₀',_⟩ := clocks ha hc hd
  obtain ⟨β,A,U,l,J,R',hβ,hA,hM,hU,hl,hsel⟩ := hnext c C τ hc hc' hC ht ht'
  obtain ⟨k₀,_,hr⟩ := assembled_models ha hu hd hc hC hA ht ht' h₀ h₀' s.pos s.thin hp hg hκ hD hU
  have hcommon := hr (le_max_left k₀ (2*C)) (le_max_right k₀ (2*C)) hβ hl J
  have hm : 1 ≤ (l:ℝ) := by linarith
  have hfinal := from_models ha hu hd hc hc' hC ht hw h₀ h₀' hA hm
    (show 0 < β+1+3 by linarith) (price α)
  filter_upwards [hbase τ ht hw,hcommon,hseed c hc C,hsel,seed_width ha hu hd,
    fits ha hm,hfinal,eventually_ge_atTop M] with b hb hfix hs hmove hwidth hfit hout hlarge
  obtain ⟨f,H,hf,hs⟩ := hs
  let δ := f / (waveCount α (L b 0) : ℝ)
  obtain ⟨hδ,hδ',hfloor⟩ := hwidth f hf
  obtain ⟨K,hK,hH,hcap⟩ := common_cap hb.1 l H J R'
  have hlaws := hb.2.2
  have hmodels := hfix (f := f) hlaws hδ hδ' hfloor hM hK hH hcap hs
    (hmove hlaws δ hδ hδ' hfloor K hK)
  have hM' : M ≤ Q b 0 ^ (1:ℝ) := by
    rw [Real.rpow_one,Q_zero]
    linarith only [hlarge,sq_nonneg (b-1/2),Real.add_one_le_exp (b^2)]
  exact hout hlaws hδ hδ' hfloor hK hH hcap hfit hM hM' hmodels.1

end GsqgSingular.Causal.Observed.Diagonal
