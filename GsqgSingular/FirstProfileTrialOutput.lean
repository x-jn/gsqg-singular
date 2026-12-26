/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileTrialExterior

@[expose] public section

/-!
# Applying the strip transfer to the actual younger scalar

The common smooth window is chosen before any trial, observation
threshold or finite truncation. The output retains the specific graph
and its sign-normalized spectral mode.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set Filter GraphLevel GraphLevel.ErrorMode FirstScale FrameChain
open Horizontal PacketBudget
open Horizontal.KernelData (Hermitian)
open Carrier.Lift (tailCost TraceBounds)

variable {α e R κ f b c C U M : ℝ} {φ : ℝ → ℝ} {h : Band.Bump e φ}
  {p : ℕ} {d : coefficientData} {u : ℝ → ℂ} {Z : Carrier.Coeff} {v : WaveBounds}

set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2500000

namespace Choice

variable (a : Choice α R (Scales.L b 0) κ h p d f u Z)
  (s : Band.Scales (α-1) R e) (hL : 2 ≤ Scales.L b 0)

def Produced (c C U M : ℝ) (v : WaveBounds) (K J I : ℕ → ℝ) (B : ℝ) (n : ℕ) : Prop :=
  let X := Input α b f c C I
  let L := Scales.L b 0
  let δ := width α L f
  let P := height α L f
  let N := waveCount α L
  let r : X → Path := TrialYoung.initialData a.period.ha a.period.hb.le B n (1/16)
  let D := priceAt (plane a.period.ha a.period.hb s h) (sizePrice U d)
  ∃ g : X → Path, Assignment α b δ f (1/16) M v J r g ∧
    ∃ Y : X → Event → ℝ, UniformGraph e (Scales.T b) Y ∧ ∀ x,
      g x = scalar a.period.pos (Scales.T b) f δ (signedDensity φ) (Y x) ∧
      f*P = 2*Real.pi*N ∧ δ = f/N ∧
      GraphData α L P δ f e D (2^5) N (selectedTrace α f U L 5 p d K) φ u (r x) (Y x) ∧
      Band.SmoothWave e φ (α-1) f (L^(-40:ℝ)) u ∧ ∀ y ∈ Band.I e, κ ≤ (u y).re

def Correction (F : a.torus (a.scale s hL).W s) (K : ℕ → ℝ)
    {I : ℕ → ℝ} (g : Input α b f c C I → a.FieldAt s hL → a.FieldAt s hL)
    (z : Input α b f c C I → a.FieldAt s hL) : Prop :=
  let L := Scales.L b 0
  let W := (a.scale s hL).W
  let w := a.primary W
  let hT := (Scales.T_pos b).le
  Continuous z ∧
  (∀ x, ‖z x‖ ≤ (a.scale s hL).lowerCost 5 * L^(-ballPower α 5)) ∧
  (∀ x, Hermitian (z x)) ∧ (∀ x t, Time.OddAt (z x) t) ∧
  (∀ x, TraceBounds hT (z x) K (L^(-ballPower α 5))) ∧
  ∀ x, Time.Follows hT (z x)
    (Time.scaledX (by decide : 4+1 ≤ 5) (F.plane.L (z x) +
      F.source w (z x) (g x (w+z x)) (a.omitted W F)))

theorem trial_output (hU : 1 ≤ U) (hhi : threshold α h ≤ U)
    (hp : 1 ≤ p) (hd : ∀ i, ∀ j ∈ Carrier.pairs p, 0 ≤ d i j)
    (hs : sizePrice U d * FirstStretch.freq (Scales.L b 0) ≤ 1/32)
    (ht : tailCost U U p d 5 + (1+U)^5 ≤ Scales.L b 0)
    (hs' : expense α b c ≤ FirstStretch.freq (Scales.L b 0))
    (H : Transfer.{0} a v (1/16) M
      (priceAt (plane a.period.ha a.period.hb s h) (sizePrice U d)))
    (C : ℝ) (K : ℕ → ℝ) :
    ∃ J : ℕ → ℝ, (∀ j, 0 ≤ J j) ∧
    ∀ (F : a.torus (a.scale s hL).W s) (I : ℕ → ℝ) (B : ℝ) (n : ℕ),
    ∀ (g : Input α b f c C I → a.FieldAt s hL → a.FieldAt s hL),
      a.Exterior s hL I B n g →
      ∀ z, a.Correction s hL F K g z → a.Produced s c C U M v K J I B n := by
  obtain ⟨J,hJ,hmain⟩ := resolve s a (one_le_two.trans hL) hU hhi hp hd hs ht H K
  refine ⟨J,hJ,?_⟩
  intro F I B n g hg z hz
  let X := Input α b f c C I
  let L := Scales.L b 0
  let P := height α L f
  let δ := width α L f
  let r : X → Path := TrialYoung.initialData a.period.ha a.period.hb.le B n (1/16)
  let W := (a.scale s hL).W
  let w := a.primary W
  let v' := fun x => g x (w+z x)
  have hδ : 0 < δ := a.period.hd
  have hr (x : X) : OnCell (Scales.T b) δ (r x) :=
    OnCell.trial a.period.ha a.period.hb.le B n hδ x
  obtain ⟨hc,hn,hreal,hodd,hjets,hfollows⟩ := hz
  obtain ⟨hg',_,_,_,htrace⟩ := hg
  have hw (x : X) : ‖w+z x‖ ≤ 1/32 ∧ Hermitian (w+z x) :=
    a.ordinary s hL hU hhi hp hd hs ht (z x) (hn x) (hreal x)
  have hv (x : X) : ‖v' x‖ ≤ sizePrice U d * FirstStretch.freq L :=
    (hg' x _ (hw x).1).2.trans (hs'.trans
      (le_mul_of_one_le_left (freq_pos (Scales.L_pos b 0)).le (sizePrice_ge U d)))
  have h₀ := hmain W F (fun _ => rfl) (fun _ => rfl) (a.scale_radius s hL hhi)
    (r := r) z v' hc hr hn hv hreal hodd hjets
    (fun x => (htrace x _ (hw x).1 (hw x).2).2.1) hfollows
  let Y := fun x => restored (Scales.T_pos b).le (w+z x)
  exact ⟨fun x => scalar a.period.pos (Scales.T b) f δ (signedDensity φ) (Y x),
    h₀.1,Y,Time.uniform_graph (Scales.T_pos b).le (u := fun x => w + z x)
      (continuous_const.add hc),
    fun x => ⟨rfl,period_identity α L (a.pos s),rfl,h₀.2 x,a.mode,a.floor⟩⟩

end Choice
end GsqgSingular.FirstProfile
