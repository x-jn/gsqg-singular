/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetInterval
public import GsqgSingular.PacketBudgetWitness

@[expose] public section

/-!
# Simultaneous realization on a continuum of intervals

The common carrier and all layer thresholds are independent of the
choice of initial segment to remove. The family includes its original
interval, and contains two distinct starting points.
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

def TrackedCuts (l α ε H C c ω : ℝ) (m p : ℕ) (φ : ℝ → ℝ) (Z : Carrier.Coeff) : Prop :=
  let g := (frame l).g
  let v := speed α (q l) (l^40) g
  let G := LateGraph.grid H l
  let η := LateGraph.eta G (radius α 30 l) 0
  ∃ a ∈ Ioo 0 (l^40), ∃ P : Moving,
    P.a = TimeChange.clock (l^40) v a ∧ P.Q = q l ∧ P.L = nextScale l ∧ P.f = ω ∧
    P.S = duration c ω (nextScale l) ∧ P.h = growth ω (nextScale l) ∧ P.r₀ = start l ∧
    (∃ x y : cuts P, (clipped P x).a = P.a ∧ (clipped P x).a < (clipped P y).a) ∧
    let lam := TimeChange.freq ω (l^40) g ∘ physical a (l^40) v
    TrackedWork (clipped P) P.a G (cap C l) ε m (fun _ => lam)
      (fun s b x y => (packetError taper (radius α 20 l) α φ s Z p b η x y:ℂ)) (epsilon l^3) ∧
    TrackedWork (clipped P) P.a G (cap C l) ε m (fun _ => lam)
      (fun s b => trailingError taper (radius α 20 l) α φ s Z p b η) (epsilon l^3)

set_option maxHeartbeats 720000 in
theorem ClockWitness.tracked {l ε ω : ℝ} {m p : ℕ} {φ : ℝ → ℝ} {Z : Carrier.Coeff}
    (hw : ClockWitness l α ε H C c ω m p φ Z)
    (ht : TrackedAt.{0} l α ε H C (2 * exponent α + 3) c ω m p φ taper Z) :
    TrackedCuts l α ε H C c ω m p φ Z := by
  let g := (frame l).g
  let v := speed α (q l) (l^40) g
  obtain ⟨a,ha,_,_,_,hl,P,h₁,h₂,h₃,h₄,h₅,h₆,h₇,_⟩ := hw
  have he : TimeChange.Evolution P.a (q l) P.S P.f (2*exponent α+3)
      (TimeChange.freq ω (l^40) g ∘ physical a (l^40) v)
      ((fun t => 1 / v t) ∘ physical a (l^40) v) := by
    rw [h₁,h₄,h₅]
    exact hl.coefficients
  have hω : 0 < ω := h₄ ▸ P.fpos
  have hL : 0 < nextScale l := h₃ ▸ zero_lt_one.trans_le P.large
  have hpos : 0 < growth ω (nextScale l) := div_pos hω (pow_pos hL _)
  have hg : c * nextScale l ≤ P.h * P.S := by
    rw [h₆,h₅]
    exact (mul_div_cancel₀ _ hpos.ne').symm.le
  refine ⟨a,ha,P,h₁,h₂,h₃,h₄,h₅,h₆,h₇,?_,ht.on_cuts (P:=P) he h₄ h₇ h₆ hg⟩
  obtain ⟨z,hz,hv⟩ := exists_between he.start
  exact ⟨⟨P.a,le_rfl,he.start⟩,⟨z,hz.le,hv⟩,rfl,hz⟩

set_option maxHeartbeats 770000 in
theorem tracked_witness (ha : 1 < α) (hu : α < 2)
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
            TrackedAt.{0} l α ε H C (2 * exponent α + 3) c ω 14 p φ taper Z ∧
            ClockWitness l α ε H C c ω 14 p φ Z ∧
            TrackedCuts l α ε H C c ω 14 p φ Z := by
  intro p
  have hp : 1 ≤ p := (by decide : 1 ≤ 2).trans (degree_ge (ballPower α 14))
  have hE : 0 < 2 * exponent α + 3 := by
    linarith only [exponent_large (zero_lt_one.trans ha) hu]
  obtain ⟨R,ε,φ,hφ,s,V,c₀,D,C₂,C₁,CQ,hV,hc₀,hD,hw⟩ := commutator_witness ha hu hH hC hc
  let := hφ.probability
  have hst := prescribed_tracked.{0} s hφ hp (by decide : 0 < 14) hH hC hc hE hD
  have hU := Band.kc_lt s hφ.profile le_rfl
  refine ⟨R,ε,φ,hφ,s,V,c₀,D,C₂,C₁,CQ,hV,hc₀,hD,?_⟩
  filter_upwards [hw,Scales.eventually_all_L hst] with b h ht i
  obtain ⟨ω,f,Z,hsol,hall,hwit⟩ := h i
  refine ⟨ω,f,Z,hsol,hall,?_⟩
  obtain ⟨H₀,_,_,htun,_,_,_,_,_,hZ,hsize,_,hband,hreal,_⟩ := hsol
  have hz (j) : Z j 0 = 0 := by
    by_contra hn
    exact (hband j 0 hn).2.2.1 rfl
  have hh : TrackedAt.{0} (Scales.L b i) α ε H C (2 * exponent α + 3) c ω 14 p φ taper Z := by
    intro F _ a P lam B
    exact ht i ω Z (htun.upper.trans hU.le) H₀ hZ.regular hz hreal hsize taper taper_window a P lam B
  exact ⟨hh,hwit,hwit.tracked hh⟩

end GsqgSingular.PacketBudget
