/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetWitness
public import GsqgSingular.LateGraphMotion

@[expose] public section

/-!
# The clock and weights of the projected problem

Both extraction estimates hold for all choices of the two natural
exponents in the moving norms. A single physical clock can be used for
all such choices.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Filter StripTimes Set
open LateGraph (Motion)
open PV.Convolution (taper)
open TimeChange (speed physical)
open TimeChange.Triangular (frame)
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 920000

variable {l α ε H C E c ω : ℝ} {m p : ℕ} {φ : ℝ → ℝ} {Z : Carrier.Coeff}

theorem motion_start (A : Motion (nextScale l) E) (α : ℝ) (b j : ℕ) :
    (A.clock α b j).r₀ = start l := by
  change 1 / nextScale l^78 = _
  rw [start,Real.rpow_neg A.positive.le,
    show (78:ℝ) = ↑(78:ℕ) by norm_num,Real.rpow_natCast,one_div]

theorem EveryClock.motion (he : EveryClock l α ε H C E c ω m p φ Z)
    (A : Motion (nextScale l) E) (hf : A.f = ω) (hc : c ≤ A.c₀) (b j : ℕ) :
    MovingCommutator (A.clock α b j) l α ε H C m p φ taper A.lam Z ∧
    TrailingCommutator (A.clock α b j) l α ε H C m p φ taper A.lam Z := by
  refine he (A.clock α b j) A.lam A.B A.law hf (motion_start A α b j).le ?_
  rw [A.growth_duration]
  exact mul_le_mul_of_nonneg_right hc A.positive.le

theorem ClockWitness.motion (hw : ClockWitness l α ε H C c ω m p φ Z)
    (he : EveryClock l α ε H C (2*exponent α+3) c ω m p φ Z) (hc : c ∈ Ioc (0:ℝ) 1) :
    ∃ A : Motion (nextScale l) (2*exponent α+3), A.f = ω ∧ A.c₀ = c ∧
      ∀ b j : ℕ,
        MovingCommutator (A.clock α b j) l α ε H C m p φ taper A.lam Z ∧
        TrailingCommutator (A.clock α b j) l α ε H C m p φ taper A.lam Z := by
  obtain ⟨a,_,_,_,_,hh,P,_,_,hL,hf,_⟩ := hw
  let v := speed α (q l) (l^40) (frame l).g
  let A : Motion (nextScale l) (2*exponent α+3) := {
    s := TimeChange.clock (l^40) v a
    c₀ := c
    f := ω
    lam := TimeChange.freq ω (l^40) (frame l).g ∘ physical a (l^40) v
    B := (fun t => 1 / v t) ∘ physical a (l^40) v
    large := hL ▸ P.large
    rate := hc
    freq := hf ▸ P.fpos
    law := hh.coefficients }
  exact ⟨A,rfl,rfl,he.motion A rfl le_rfl⟩

theorem motion_witness (ha : 1 < α) (hu : α < 2) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hc : c ∈ Ioc (0:ℝ) 1) :
    let p := degree (ballPower α 14)
    ∃ (R ε : ℝ) (φ : ℝ → ℝ) (hφ : Band.Bump ε φ),
      Band.Scales (α-1) R ε ∧
      ∃ (V c₀ : ℝ) (D : coefficientData) (C₂ C₁ CQ : ℕ → ℕ → ℝ),
        0 < V ∧ 0 < c₀ ∧ (∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ D b z) ∧
        ∀ᶠ s : ℝ in atTop, ∀ i : ℕ,
          let l := Scales.L s i
          ∃ (ω : ℝ) (f : ℝ → ℂ) (Z : Carrier.Coeff),
            Carrier.WaveAt α ε R R 1 (nextScale l) V c₀ φ hφ p D C₂ C₁ CQ ω f Z ∧
            ∃ A : Motion (nextScale l) (2*exponent α+3), A.f = ω ∧ A.c₀ = c ∧
              ∀ b j : ℕ,
                MovingCommutator (A.clock α b j) l α ε H C 14 p φ taper A.lam Z ∧
                TrailingCommutator (A.clock α b j) l α ε H C 14 p φ taper A.lam Z := by
  intro p
  obtain ⟨R,ε,φ,hφ,s,V,c₀,D,C₂,C₁,CQ,hV,hc₀,hD,hw⟩ :=
    commutator_witness ha hu hH hC hc.1
  refine ⟨R,ε,φ,hφ,s,V,c₀,D,C₂,C₁,CQ,hV,hc₀,hD,?_⟩
  filter_upwards [hw] with s h i
  obtain ⟨ω,f,Z,hZ,he,hc₁⟩ := h i
  exact ⟨ω,f,Z,hZ,hc₁.motion he hc⟩

end GsqgSingular.PacketBudget
