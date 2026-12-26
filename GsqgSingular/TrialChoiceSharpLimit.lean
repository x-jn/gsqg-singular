/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialChoiceSharp

@[expose] public section

/-! # Uniform convergence of the optimal rate -/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.TrialChoice

open MeasureTheory Horizontal.VerticalJet
open LateGraph Propagator Hyperplane Carrier
open StripProfile (waveDegree)
open FirstScale (duration)
open Band (density both JetBound SmoothWave)
open PacketBudget (coefficientData)
open scoped ComplexConjugate RealInnerProductSpace

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000

variable {α ε R L E B ρ c₀ d C : ℝ} {φ : ℝ → ℝ} {M m p b c : ℕ}
    {H : ℕ → ℝ} {D : coefficientData} {C₂ C₁ CQ : ℕ → ℕ → ℝ}
    {w : StripProfile α ε φ} {σ : Band.Scales (α-1) R ε}
    [IsProbabilityMeasure (density φ)]

/-- A curve of infima identifies an admissible wave at each sufficiently
large scale and never uses the infimum of an empty or unbounded set there. -/
def leastCurve (w : StripProfile α ε φ) (σ : Band.Scales (α-1) R ε)
    (p M m b c : ℕ) (E c₀ d C : ℝ) (H : ℕ → ℝ) (D : coefficientData)
    (C₂ C₁ CQ : ℕ → ℕ → ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∃ W : Frozen w σ p M m b c E 1 0 c₀ d C H D C₂ C₁ CQ L,
    (logarithmicGains W).Nonempty ∧ BddBelow (logarithmicGains W) ∧
    g L = sInf (logarithmicGains W)

theorem leastCurve.limit (hd : 0 < d) (hc : c₀ ∈ Ioc (0:ℝ) 1)
    (hE : 3 ≤ E) {g : ℝ → ℝ}
    (hg : leastCurve w σ p M m b c E c₀ d C H D C₂ C₁ CQ g) :
    Tendsto g atTop (𝓝 (2*c₀)) := by
  apply tendsto_order.mpr
  constructor
  · intro t ht
    obtain ⟨u,ht',hu⟩ := exists_between ht
    filter_upwards [hg,sharp_bounds w σ M hd hc hE hu (lt_add_one (2*c₀))]
      with L hL h
    obtain ⟨W,_,_,he⟩ := hL
    rw [he]
    exact ht'.trans_le (h W).2.2.1
  · intro t ht
    obtain ⟨v,hv,ht'⟩ := exists_between ht
    filter_upwards [hg,sharp_bounds w σ M hd hc hE (sub_one_lt (2*c₀)) hv]
      with L hL h
    obtain ⟨W,_,_,he⟩ := hL
    rw [he]
    exact (h W).2.2.2.trans_lt ht'

/-- A single profile works for all the exponents in the time estimates
and all the fixed orders of the estimates. -/
theorem sharp_limit (ha : 1 < α) (hu : α < 2) :
    ∃ (R ε : ℝ) (φ : ℝ → ℝ) (w : StripProfile α ε φ) (σ : Band.Scales (α-1) R ε),
    have _hprob := w.bump.probability
    ∃ d > 0, ∃ H : ℕ → ℝ, ∀ (M m p : ℕ), 1 ≤ p →
    ∀ E : ℝ, 3 ≤ E → ∀ c₀ ∈ Ioc (0:ℝ) 1,
    ∃ (b c : ℕ) (D : coefficientData) (C₂ C₁ CQ : ℕ → ℕ → ℝ) (C : ℝ),
      0 < C ∧
      (∃ g, leastCurve w σ p M m b c E c₀ d C H D C₂ C₁ CQ g) ∧
      ∀ g, leastCurve w σ p M m b c E c₀ d C H D C₂ C₁ CQ g →
        Tendsto g atTop (𝓝 (2*c₀)) := by
  classical
  obtain ⟨R,ε,φ,w,σ,d,hd,H,h⟩ := sharp_minimum ha hu
  have _hprob := w.bump.probability
  refine ⟨R,ε,φ,w,σ,d,hd,H,?_⟩
  intro M m p hp E hE c₀ hc
  obtain ⟨b,c,D,C₂,C₁,CQ,C,hC,hW,hg⟩ := h M m p hp E hE c₀ hc
  refine ⟨b,c,D,C₂,C₁,CQ,C,hC,?_,fun _ hcurve => leastCurve.limit hd hc hE hcurve⟩
  let wave (L : ℝ) := Frozen w σ p M m b c E 1 0 c₀ d C H D C₂ C₁ CQ L
  refine ⟨fun L => if hn : Nonempty (wave L) then
    sInf (logarithmicGains (Classical.choice hn)) else 0,?_⟩
  filter_upwards [hW,hg _ _ (sub_one_lt (2*c₀)) (lt_add_one (2*c₀))] with L hn hbounds
  have hw := hbounds (Classical.choice hn)
  exact ⟨Classical.choice hn,hw.1,hw.2.1,dite_eq_left hn⟩

end GsqgSingular.TrialChoice
