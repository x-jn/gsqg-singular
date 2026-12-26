/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileBasis
public import GsqgSingular.FirstProfileFamily
public import GsqgSingular.FirstProfileSelection
public import GsqgSingular.FirstProfileErrors
public import GsqgSingular.CarrierStripTransfer

@[expose] public section

/-!
# Joint choice of the first frequency, kernel and matrix bounds

A coefficient table and the bounds for the output matrix are fixed
before the large parameter. The common initial window is then chosen
before the parameter space of the strip data.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set Filter GraphLevel GraphLevel.ErrorMode FirstScale FrameChain
open PacketBudget
open Carrier.Lift (leadCost tailCost)
open scoped Real Topology

variable {α e R κ f b lo hi γ : ℝ} {φ : ℝ → ℝ} {h : Band.Bump e φ}
  {p : ℕ} {d : coefficientData} {u : ℝ → ℂ} {Z : Carrier.Coeff}

def Transfer (a : Choice α R (Scales.L b 0) κ h p d f u Z) (v : WaveBounds)
    (γ M D : ℝ) : Prop :=
  let L := Scales.L b 0
  let δ := width α L f
  ∀ H : ℕ → ℝ, (∀ i, 0 ≤ H i) → ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
    ∀ {X : Type*} [TopologicalSpace X] {r : X → Path} {Y : X → Event → ℝ},
    (∀ i, OnCell (Scales.T b) δ (r i)) →
    (∀ i, GraphData α L (height α L f) δ f e D (2^5) (waveCount α L) H
      φ u (r i) (Y i)) →
    UniformGraph e (Scales.T b) Y →
    Assignment α b δ f γ M v K r
      (fun i => scalar a.period.pos (Scales.T b) f δ (signedDensity φ) (Y i))

def sizePrice (U : ℝ) (d : coefficientData) := |leadCost U U 5 d| + 1

theorem sizePrice_ge (U : ℝ) (d : coefficientData) : 1 ≤ sizePrice U d :=
  le_add_of_nonneg_left (abs_nonneg _)

set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 1800000

theorem prepare (ha : 1 < α) (hu : α < 2) (s : Band.Scales (α-1) R e)
    (h : Band.Bump e φ) (hp : 1 ≤ p) (hγ : 0 < γ)
    (hl : 0 < lo) (hl' : lo ≤ bottom α h) (hh' : threshold α h ≤ hi) :
    let U := max 1 hi
    ∃ (κ : ℝ) (d : coefficientData), 0 < κ ∧ (∀ i, ∀ z ∈ Carrier.pairs p, 0 ≤ d i z) ∧
    ∃ c C M : ℝ, 0 < c ∧ 0 < C ∧ 0 ≤ M ∧
    ∀ v : WaveBounds, v.good → v.lo = lo → v.hi = hi → v.lower ≤ c → C ≤ v.upper →
    ∀ᶠ b : ℝ in atTop,
      let L := Scales.L b 0
      let B := sizePrice U d
      2 ≤ L ∧ B * FirstStretch.freq L ≤ 1/32 ∧ tailCost U U p d 5 + (1+U)^5 ≤ L ∧
      ∃ f u Z, ∃ a : Choice α R L κ h p d f u Z,
        Transfer a v γ M (priceAt (plane ha hu s h) B) := by
  intro U
  obtain ⟨κ,d,hκ,hd,hw⟩ := basis ha hu s h hp
  let B := sizePrice U d
  have hB := zero_le_one.trans (sizePrice_ge U d)
  have hD := hB.trans (priceAt_ge (plane ha hu s h) hB)
  have hh := hl'.trans ((interval s h).trans hh')
  obtain ⟨c,C,M,hc,hC,hM,hmain⟩ := first_family ha hu s h hl hh hκ hD
    (by norm_num : (0:ℝ) ≤ 2^5) hγ
  refine ⟨κ,d,hκ,hd,c,C,M,hc,hC,hM,?_⟩
  intro v hv hv₁ hv₂ hv₃ hv₄
  have hL : Tendsto (fun b => Scales.L b 0) atTop atTop := by
    simpa only [Scales.L_zero] using Real.tendsto_exp_atTop
  filter_upwards [hL.eventually_ge_atTop 2,hL.eventually (eventual_strip_small B),
    hL.eventually_ge_atTop (tailCost U U p d 5 + (1+U)^5),hw,
    hmain v hv hv₁ hv₂ hv₃ hv₄] with b h₂ hsmall htail hchoice H
  obtain ⟨f,u,Z,a⟩ := hchoice
  refine ⟨h₂,hsmall,htail,f,u,Z,a,?_⟩
  intro H₀ h₀
  obtain ⟨K,hK,h₁⟩ := H H₀ h₀
  refine ⟨K,hK,?_⟩
  intro X _ r Y hr hY hy
  exact h₁ a.period.pos rfl rfl (period_identity α _ (a.pos s))
    ⟨hl'.trans a.band.1,a.band.2.trans hh'⟩ a.mode a.floor hr hY hy

end GsqgSingular.FirstProfile
