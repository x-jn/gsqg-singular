/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialChoiceProgram
public import GsqgSingular.TrialChoiceRaw
public import GsqgSingular.MovingProfileAssemble

@[expose] public section

/-! # Reduction to the single selected lattice evolution -/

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

open TrialUpdate (packetRate packetRate_bounds)
open MovingProfile (LatticeRows raw_of_lattice)

variable {c U U' τ : ℝ}

/-- Exact constants at which the packet outputs are read. -/
def lattice (σ : Band.Scales (α-1) R ε) (w : StripProfile α ε φ)
    (U' τ κ K : ℝ) (hc : 0 < c) (hu : 1 ≤ U)
    (Z : Program w σ (packetRate α c) d H) : Prop :=
  let P := slowProfile w.lower w.upper σ w.bump
  let a := fixedParams w.lower w.upper σ w.bump hc hu Z.A
  LatticeRows a c U' τ ε κ K φ 8 P Z.A 14 (truncation α) (energyOrder α) (jetOrder α)
    (packetRate_bounds (zero_lt_one.trans w.lower) hc).2.1

/-- The input contains the particular rate, actual physical projection,
and arbitrary slow profile at each row. -/
def latticeGoal (w : StripProfile α ε φ) (σ : Band.Scales (α-1) R ε) : Prop :=
  ∀ {d κ K : ℝ} {H : ℕ → ℝ}, 0 < κ → κ ≤ d → 0 ≤ K → H 1 ≤ K →
    ∀ {c U U' τ : ℝ} (hc : 0 < c), c ≤ 1 → ∀ hu : 1 ≤ U, 0 < τ → τ ≤ 1 → U ≤ U' →
      ∀ Z : Program w σ (packetRate α c) d H, lattice σ w U' τ κ K hc hu Z

theorem of_lattice (w : StripProfile α ε φ) (σ : Band.Scales (α-1) R ε)
    (h : latticeGoal w σ) : lateChoice w.lower w.upper σ w.bump := by
  obtain ⟨d,hd,H,hZ⟩ := programs w σ
  intro κ₁ hκ₁
  refine ⟨min κ₁ d,max 0 (H 1),lt_min hκ₁ hd,min_le_left _ _,le_max_left _ _,?_⟩
  intro c U τ U' hc hc' hu ht ht' hu'
  obtain ⟨hp,hb,_⟩ := packetRate_bounds (zero_lt_one.trans w.lower) hc
  obtain ⟨Z⟩ := hZ _ ⟨hp,hb⟩
  refine ⟨Z.A,Z.floor,?_⟩
  exact raw_of_lattice hc ht ht' (show 0 < (14:ℕ) by decide)
    (h (lt_min hκ₁ hd) (min_le_right _ _) (le_max_left _ _) (le_max_right _ _)
      hc hc' hu ht ht' hu' Z)

end GsqgSingular.TrialChoice
