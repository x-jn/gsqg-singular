/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetRealization
public import GsqgSingular.WaveClockExample

@[expose] public section

/-!
# Nonemptiness of the full commutator test

The triangular matrix supplies a genuine physical clock. The profile,
terminal frequency, finite wave and error in the work space are obtained
for every layer. This is a test of the extraction bound. It does not
assert that the driving matrix is realized by a solution of the PDE.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Filter StripTimes Set FirstScale
open LateGraph (Moving)
open PV.Convolution (taper)
open TimeChange (Late speed physical)
open TimeChange.Triangular (frame)
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512

variable {α H C c : ℝ}

def ClockWitness (l α ε H C c ω : ℝ) (m p : ℕ)
    (φ : ℝ → ℝ) (Z : Carrier.Coeff) : Prop :=
  let g := (frame l).g
  let v := speed α (q l) (l^40) g
  let S := duration c ω (nextScale l)
  ∃ a ∈ Ioo 0 (l^40),
    TimeChange.freq ω (l^40) g a = q l ^ exponent α ∧
    (∀ u ∈ Icc 0 (l^40), TimeChange.freq ω (l^40) g u = q l ^ exponent α → u = a) ∧
    (∫ t in (0:ℝ)..a, v t) ≤ q l ^ (-1000:ℝ) ∧
    Late a (l^40) α 1 l (q l) S ω g (fun _ => 1) (fun _ => 1) v (exponent α) ∧
    ∃ P : Moving,
      P.a = TimeChange.clock (l^40) v a ∧ P.Q = q l ∧ P.L = nextScale l ∧ P.f = ω ∧
      P.S = S ∧ P.h = growth ω (nextScale l) ∧ P.r₀ = start l ∧
      MovingCommutator P l α ε H C m p φ taper (TimeChange.freq ω (l^40) g ∘ physical a (l^40) v) Z ∧
      TrailingCommutator P l α ε H C m p φ taper (TimeChange.freq ω (l^40) g ∘ physical a (l^40) v) Z

set_option maxHeartbeats 770000 in
theorem commutator_witness (ha : 1 < α) (hu : α < 2)
    (hH : 0 ≤ H) (hC : 0 ≤ C) (hc : 0 < c) :
    let p := degree (ballPower α 14)
    ∃ (R ε : ℝ) (φ : ℝ → ℝ) (hφ : Band.Bump ε φ),
      Band.Scales (α-1) R ε ∧
      ∃ (V c₀ : ℝ) (D : coefficientData) (C₂ C₁ CQ : ℕ → ℕ → ℝ),
        0 < V ∧ 0 < c₀ ∧ (∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ D b z) ∧
        ∀ᶠ b : ℝ in atTop, ∀ i : ℕ,
          let l := Scales.L b i
          ∃ (ω : ℝ) (f : ℝ → ℂ) (Z : Carrier.Coeff),
            Carrier.WaveAt α ε R R 1 (nextScale l) V c₀ φ hφ p D C₂ C₁ CQ ω f Z ∧
            EveryClock l α ε H C (2 * exponent α + 3) c ω 14 p φ Z ∧
            ClockWitness l α ε H C c ω 14 p φ Z := by
  intro p
  have hp : 1 ≤ p := (by decide : 1 ≤ 2).trans (degree_ge (ballPower α 14))
  have hE : 0 < 2 * exponent α + 3 := by
    linarith only [exponent_large (zero_lt_one.trans ha) hu]
  obtain ⟨R,ε,hε,h⟩ := Band.scales_exist (show α-1 ∈ Ioo (0:ℝ) 1 from
    ⟨by linarith,by linarith⟩)
  obtain ⟨φ,hφ⟩ := Band.bump_exists hε
  let := hφ.probability
  have s := h ε hε le_rfl
  obtain ⟨hlo,hlh,V,c₀,D,C₂,C₁,CQ,hV,hc₀,hD,hw⟩ :=
    carrier_moving s hφ hp (by decide : 0 < 14) hH hC hc hE
  have ht := TimeChange.Triangular.clock_exists (zero_lt_one.trans ha) hu
    (le_refl (exponent α)) hlo hlh hc
  refine ⟨R,ε,φ,hφ,s,V,c₀,D,C₂,C₁,CQ,hV,hc₀,hD,?_⟩
  filter_upwards [Scales.eventually_all_L hw,Scales.eventually_all_L ht,
    Scales.eventually_all_L (tendsto_next.eventually_ge_atTop 1)] with b hb ht hL i
  obtain ⟨ω,f,Z,hω,hsol,hwork⟩ := hb i
  obtain ⟨a,ha₀,hjoin,huniq,hsmall,hlate⟩ := ht i ω hω
  exact ⟨ω,f,Z,hsol,hwork,a,ha₀,hjoin,huniq,hsmall,hlate,
    hwork.realize hc (hlo.trans_le hω.1) (hL i) hlate⟩

end GsqgSingular.PacketBudget
