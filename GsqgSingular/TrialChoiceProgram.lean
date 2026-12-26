/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialChoiceWaves
public import GsqgSingular.TrialChoiceClock
public import GsqgSingular.EarlyEnergyTable
public import GsqgSingular.GraphKernelLinear
public import GsqgSingular.BandSmoothJet
public import GsqgSingular.PacketBudgetCarrier

@[expose] public section

/-! # Selection order for the carrier, horizontal inverse and trace exponents -/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.TrialChoice

open MeasureTheory Horizontal.VerticalJet
open LateGraph Propagator Hyperplane
open StripProfile (waveDegree)
open Band (density JetBound SmoothWave)
open PacketBudget (coefficientData ballPower)
open StripTimes (exponent nextScale)
open EarlyEnergy.Stream.Joining (Table)

set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

variable {α ε R L c₀ d C κ K : ℝ} {φ : ℝ → ℝ}
    {H : ℕ → ℝ} {w : StripProfile α ε φ} {σ : Band.Scales (α-1) R ε}
    [IsProbabilityMeasure (density φ)]

def truncation (α : ℝ) : ℕ := PacketBudget.degree (ballPower α 14)
def waveCost (α : ℝ) : ℕ := waveDegree α 15 ⌈clockPower α⌉₊
def energyOrder (α : ℝ) : ℕ := 30*⌈clockPower α⌉₊+200
def jetOrder (α : ℝ) : ℕ := WeightedStep.movingFloor α (clockPower α) 14 (energyOrder α)

/-- These quantities precede the projection constant of the older cells. -/
structure Program (w : StripProfile α ε φ) (σ : Band.Scales (α-1) R ε)
    (c₀ d : ℝ) (H : ℕ → ℝ) where
  rate : c₀ ∈ Ioc (0:ℝ) 1
  D : coefficientData
  C₂ : ℕ → ℕ → ℝ
  C₁ : ℕ → ℕ → ℝ
  CQ : ℕ → ℕ → ℝ
  C : ℝ
  Q : ℝ
  A : ℕ → ℝ
  nonneg : ∀ a, ∀ z ∈ Carrier.pairs (truncation α), 0 ≤ D a z
  pos : 0 < C
  profile : GraphKernel.ProfileJet ε 14 (signedProfile φ) Q
  floor : ∀ k, exponent α ≤ A k
  supported : ∀ᶠ l : ℝ in atTop,
    Table w σ 14 (energyOrder α) (jetOrder α) (clockPower α) C (by decide) profile
      15 (waveCost α) A l ∧
    Nonempty (Frozen w σ (truncation α) 15 14 (energyOrder α) (jetOrder α)
      (clockPower α) 1 0 c₀ d C H D C₂ C₁ CQ (nextScale l))

/-- The frequency window, the positivity constant and the first-derivative
bound are valid with any subsequently chosen packet rate. -/
theorem programs (w : StripProfile α ε φ) (σ : Band.Scales (α-1) R ε) :
    ∃ d > 0, ∃ H : ℕ → ℝ, ∀ c₀ ∈ Ioc (0:ℝ) 1, Nonempty (Program w σ c₀ d H) := by
  obtain ⟨d,hd,H,hZ⟩ := frozen w σ
  obtain ⟨Q,hQ⟩ := GraphKernel.signed_profileJet w.bump 14
  have hp : 1 ≤ truncation α :=
    (show 1 ≤ (2:ℕ) by decide).trans (PacketBudget.degree_ge _)
  refine ⟨d,hd,H,?_⟩
  intro c₀ hc₀
  obtain ⟨D,C₂,C₁,CQ,C,hD,hC,hℓ⟩ := hZ 15 14 (energyOrder α) (jetOrder α)
    hp (le_refl (1:ℝ)) (le_refl (0:ℝ)) (clockPower α) hc₀ le_rfl le_rfl
  obtain ⟨A,hA,ht⟩ := EarlyEnergy.Stream.Joining.table w σ 14 (energyOrder α) (jetOrder α)
    (clockPower α) C (by decide) hQ 15 (waveCost α)
  exact ⟨⟨hc₀,D,C₂,C₁,CQ,C,Q,A,hD,hC,hQ,hA,ht.and (PacketBudget.tendsto_next.eventually hℓ)⟩⟩

namespace Program

variable (Z : Program w σ c₀ d H)

abbrev Cell (l : ℝ) := Frozen w σ (truncation α) 15 14 (energyOrder α) (jetOrder α)
  (clockPower α) 1 0 c₀ d Z.C H Z.D Z.C₂ Z.C₁ Z.CQ (nextScale l)

abbrev Trace (l : ℝ) := Table w σ 14 (energyOrder α) (jetOrder α) (clockPower α)
  Z.C (by decide) Z.profile 15 (waveCost α) Z.A l

theorem at_scale : ∀ᶠ l : ℝ in atTop, Z.Trace l ∧ Nonempty (Z.Cell l) := Z.supported

theorem wave_data (W : Z.Cell L) (hκ : κ ≤ d) (hK : H 1 ≤ K) :
    SmoothWave ε φ (α-1) W.l ((nextScale L)^(-40:ℝ)) W.f ∧
    JetBound ε W.f 1 K ∧ (∀ x ∈ Band.I ε, κ ≤ (W.f x).re) := by
  obtain ⟨_,_,_,_,_,_,hf,hpos,_⟩ := W.wave
  exact ⟨hf,(W.jet 1).weaken hK,fun x hx => hκ.trans (hpos x hx)⟩

theorem JetConstants (W : Z.Cell L) : ∀ j, 0 ≤ H j := fun j => (W.jet j).nonneg

end Program

end GsqgSingular.TrialChoice
