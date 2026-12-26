/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfilePrepare
public import GsqgSingular.FirstProfileSelected

@[expose] public section

/-!
# From a continuous selection on the first lattice to a strip family

All quantities in this reduction are the actual torus response and
the finite Fourier carrier. The unresolved nonlinear input consists
of a correction and a composed exterior term with the stated estimates
and evolution. The construction makes no choice of a solution for an
arbitrary exterior datum.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set GraphLevel GraphLevel.ErrorMode FirstScale FrameChain
open Horizontal PacketBudget
open Horizontal.KernelData (Strip Hermitian)
open Carrier.Lift (leadCost tailCost TraceBounds)

variable {α e R κ L f b U γ M : ℝ} {φ : ℝ → ℝ} {h : Band.Bump e φ}
  {p : ℕ} {d : coefficientData} {u : ℝ → ℂ} {Z : Carrier.Coeff} {v : WaveBounds}

namespace Choice

variable (a : Choice α R L κ h p d f u Z) (W : Weights (Time.J (FirstStretch.time L)))

abbrev layer := Strip W (Mixed.first (waveCount α L) a.count) e 5

def primary : a.layer W :=
  Carrier.Lift.wave W (Carrier.Lift.first _ a.count) 5 a.carrier.regular (carrierAmplitude L f) p

abbrev torus (s : Band.Scales (α-1) R e) :=
  (onTorus s h a.period).TorusResponse W (Mixed.first _ a.count)

def omitted {s : Band.Scales (α-1) R e} (F : a.torus W s) : a.layer W :=
  Carrier.Lift.defect (Carrier.Lift.first _ a.count) F.plane a.carrier a.region (carrierAmplitude L f)

end Choice

set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 2500000

universe u₀

theorem resolve (s : Band.Scales (α-1) R e)
    (a : Choice α R (Scales.L b 0) κ h p d f u Z)
    (hL : 1 ≤ Scales.L b 0)
    (hU : 1 ≤ U) (hhi : threshold α h ≤ U)
    (hp : 1 ≤ p) (hd : ∀ i, ∀ j ∈ Carrier.pairs p, 0 ≤ d i j)
    (hs : sizePrice U d * FirstStretch.freq (Scales.L b 0) ≤ 1/32)
    (ht : tailCost U U p d 5 + (1+U)^5 ≤ Scales.L b 0)
    (H : Transfer.{u₀} a v γ M (priceAt (plane a.period.ha a.period.hb s h) (sizePrice U d)))
    (K : ℕ → ℝ) :
    ∃ J : ℕ → ℝ, (∀ i, 0 ≤ J i) ∧
    ∀ (W : Weights (Time.J (FirstStretch.time (Scales.L b 0)))) (F : a.torus W s),
      (∀ t, W.w t = 1) → (∀ t, W.ω t = f) → (∀ t, W.ρ t ≤ U) →
    ∀ {X : Type u₀} [TopologicalSpace X] {r : X → Path} (z g : X → a.layer W),
      let L := Scales.L b 0
      let δ := width α L f
      let B := sizePrice U d
      let w := a.primary W
      let hT := (Scales.T_pos b).le
      Continuous z →
      (∀ i, OnCell (Scales.T b) δ (r i)) →
      (∀ i, ‖z i‖ ≤ (1+f)^5 * Propagator.firstJetWeight
        (Propagator.jetRatio α L) (1/L^78) 5 0 * L^(-ballPower α 5)) →
      (∀ i, ‖g i‖ ≤ B * FirstStretch.freq L) →
      (∀ i, Hermitian (z i)) → (∀ i t, Time.OddAt (z i) t) →
      (∀ i, TraceBounds hT (z i) K (L^(-ballPower α 5))) →
      (∀ i, Time.Trace hT (w+z i) (g i)
        (fun t => PeriodicYoung.potential α δ (r i t))) →
      (∀ i, Time.Follows hT (z i)
        (Time.scaledX (by decide : 4+1 ≤ 5)
          (F.plane.L (z i) + F.source w (z i) (g i) (a.omitted W F)))) →
      Assignment α b δ f γ M v J r
        (fun i => scalar a.period.pos (Scales.T b) f δ (signedDensity φ) (restored hT (w+z i))) ∧
      ∀ i, GraphData α L (height α L f) δ f e
        (priceAt (plane a.period.ha a.period.hb s h) B) (2^5) (waveCount α L)
        (selectedTrace α f U L 5 p d K) φ u (r i) (restored hT (w+z i)) := by
  have hf := a.pos s
  obtain ⟨J,hJ,hmain⟩ := H (selectedTrace α f U (Scales.L b 0) 5 p d K)
    (selectedTrace_nn α hf U (Scales.L b 0) 5 p d K)
  refine ⟨J,hJ,?_⟩
  intro W F hw hω hρ X _ r z g
  dsimp only
  intro hc hr hz hg hreal hodd hjet he hfollow
  have hT := Scales.T_pos b
  let L := Scales.L b 0
  have hg₀ (i : X) : GraphData α L (height α L f) (width α L f) f e
      (priceAt (plane a.period.ha a.period.hb s h) (sizePrice U d)) (2^5) (waveCount α L)
      (selectedTrace α f U L 5 p d K) φ u (r i) (restored hT.le (a.primary W + z i)) := by
    exact of_selected F hL hT h (by decide) rfl rfl rfl hw hω
      (period_identity α _ hf) a.carrier a.region a.resolves a.mode hp hd a.entries
      hf (a.band.2.trans hhi) hU hρ (sizePrice_ge U d)
      (add_le_add_left (le_abs_self _) 1) ht hs le_rfl (hn := (by decide : 4+1 ≤ 5))
      (z := z i) (g := g i) (hz i) (hg i) (hreal i) (hodd i) (hjet i) (he i) (hfollow i)
  exact ⟨hmain (X := X) (r := r) (Y := fun i => restored hT.le (a.primary W + z i)) hr hg₀
    (Time.uniform_graph hT.le (u := fun i => a.primary W + z i) (continuous_const.add hc)),hg₀⟩

end GsqgSingular.FirstProfile
