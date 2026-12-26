/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetMatched
public import GsqgSingular.PacketBudgetMotionSmall

@[expose] public section

/-!
# Physical interpretation on every admissible motion

The observation is the difference of two actual graph series. Both
series have their linear input restricted to degrees at least two.
The pointwise identity below carries no extra small norm conditions.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped Horizontal.VerticalJet StripTimes Filter
open LateGraph (Motion Moving eta)
open LateGraph.Moving.Stretch (finiteKernel)
open PreparedYoung.Packet (series)
open Carrier.Lift.Allowance (shellPath)
open LateStart (localized pureWave pureTail)
open PV.Convolution (taper)
open Propagator (StripProfile signedProfile)
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1600000

variable {l α ε H C E c Q Ω δ : ℝ} {m p : ℕ} {φ : ℝ → ℝ}
    {Z : Carrier.Coeff} {D : coefficientData}

def residualValue (w : StripProfile α ε φ) (hm : 0 < m)
    (hQ : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
    (H C : ℝ) (p : ℕ) (hZ : ∀ i k, Carrier.Regular ε (Z i k))
    (A : Motion (nextScale l) E) (b j : ℕ)
    (t : (A.clock α b j).Time) (x : ℝ) (y : domain ε) : ℂ :=
  let P := A.clock α b j
  let S := A.stretch α b j
  let G := LateGraph.grid H l
  let K := cap C l
  let Δ := radius α 30 l
  let a := P.admissible (show 0 ≤ K from sq_nonneg _)
  let D := finiteKernel (LateGraph.Moving.Stretch.data w hm hQ) taper_window (radius α 20 l)
  let X := shellPath P G K m hZ
  let z := (eta G Δ 0 x:ℂ)
  let U := localized a Δ p X
  let L := (S.kernel D).act G K
  let O := observe G (ENNReal.ofReal K) P.W m t x y
  O (L (series a Δ p X) + S.Q D U) -
    O (L (pureTail p z X) + S.Q D (pureWave p z X))

theorem residual_identity (w : StripProfile α ε φ) (hm : 0 < m)
    (hQ : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
    (hH : 0 ≤ H) (hC : 0 ≤ C) (hΩ : 0 < Ω)
    (hc : 0 < c) (hδ : 0 < δ) (E : ℝ) (hp : 1 ≤ p)
    (hD : ∀ a, ∀ z ∈ Carrier.pairs p, 0 ≤ D a z) :
    ∀ᶠ l : ℝ in atTop, ∀ A : Motion (nextScale l) E,
      c ≤ A.c₀ → δ ≤ A.f → A.f ≤ Ω →
      ∀ (f : ℝ → ℂ) (Z : Carrier.Coeff)
        (s : Carrier.Solution α ε A.f (nextScale l ^ (-40:ℝ)) φ f p Z),
      Carrier.Region α ε A.f φ → Carrier.Resolves α ε A.f (nextScale l ^ (-40:ℝ)) φ →
      Carrier.Controlled p ε (nextScale l ^ (-40:ℝ)) Z D →
      (∀ u x y, (Carrier.displacement p Z u (x,y) : ℂ) = Carrier.polynomial p Z u x y) →
      ∀ (b j : ℕ) (t : (A.clock α b j).Time) x y,
        residualValue w hm hQ H C p s.regular A b j t x y =
          trailingError taper (radius α 20 l) α φ (A.lam t) Z p ((A.clock α b j).r t)
            (eta (LateGraph.grid H l) (radius α 30 l) 0) x y := by
  obtain ⟨B,v,hB,_,ht⟩ := cut_uniform w.lower w.upper hH hC hΩ
  have hsmall := motion_small α w.bump hc hδ hΩ.le (hB m).le E m hp hD
  filter_upwards [ht,hsmall] with l hh hs A hr hf hf' f Z s hR hres hsize hreal b j t x y
  have hb := hh.2 (A.clock α b j) hf' m 0 (Nat.zero_le _)
  have hK : 0 ≤ cap C l := sq_nonneg _
  obtain ⟨hu,hv⟩ := hs A hr hf hf' f Z s hR hres hsize b j _ _ _ _ hK hb
  exact packet_residual_observe (A.stretch α b j) (match_kernel w hm hQ taper_window _)
    taper_window.one hh.1 hK hb hp s.regular hreal t x y hu (hv x)

end GsqgSingular.PacketBudget
