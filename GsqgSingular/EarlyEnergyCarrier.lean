/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyTrace
public import GsqgSingular.LateProfileCarrier
public import GsqgSingular.CarrierWave

@[expose] public section

/-!
# Joining estimates from the same carrier at every order

Only the leading harmonic and the increments require initial estimates
from the backward solver. The derivative of the remaining primitive
is obtained here from the coefficient table of the prescribed carrier.
-/

noncomputable section
open Set Filter Real
namespace GsqgSingular.EarlyEnergy.Stream.Joining
open GraphLevel GraphLevel.Estimates
open StripTimes (q nextScale exponent q_ge_one)
open PacketBudget (rounds mass radius coefficientData tendsto_next)
open PreparedYoung (packetGrid)
open LateProfile.Initial (carrier_budget)
open LateGraph (eta)

variable {α C H c e l Ω A B R ρ M c₁ r ω : ℝ} {φ : ℝ → ℝ} {p m : ℕ}
  {T : coefficientData} {Z : Carrier.Coeff} {f : ℝ → ℂ}
  {C₂ C₁ CQ : ℕ → ℕ → ℝ} {z : Initial α C H c e l φ}

def CarrierPart (z : Initial α C H c e l φ) (Ω : ℝ) (p : ℕ) (T : coefficientData) : Prop :=
  let μ := nextScale l ^ (-40:ℝ)
  let η := eta (packetGrid H l) (radius α 30 l) 0
  ∃ (ω r : ℝ) (f : ℝ → ℂ) (Z : Carrier.Coeff),
    Carrier.Solution α e ω μ φ f p Z ∧ Carrier.Region α e ω φ ∧
    Carrier.Resolves α e ω μ φ ∧ 0 < ω ∧ ω ≤ Ω ∧
    Carrier.Controlled p e μ Z T ∧ 0 ≤ r ∧ r ≤ z.re ∧
    ∀ x, ∀ y ∈ bands e, z.D (x,y) =
      Carrier.traceValue 2 p 0 (Carrier.prim α e ω μ φ p Z) η r (x,y)

theorem CarrierPart.of_wave {h : Band.Bump e φ}
    (hw : Carrier.WaveAt α e R ρ M (nextScale l) Ω c₁ φ h p T C₂ C₁ CQ ω f Z)
    (hr : 0 ≤ r) (hr' : r ≤ z.re)
    (hD : ∀ x, ∀ y ∈ bands e, z.D (x,y) = Carrier.traceValue 2 p 0
      (Carrier.prim α e ω (nextScale l ^ (-40:ℝ)) φ p Z)
      (eta (packetGrid H l) (radius α 30 l) 0) r (x,y)) :
    CarrierPart z Ω p T := by
  obtain ⟨h₁,h₂,h₃,_,_,_,_,_,h₄,h₅,h₆,_⟩ := hw
  exact ⟨ω,r,f,Z,h₅,h₁,h₄,h₂,h₃,h₆,hr,hr',hD⟩

def PairJets (z : Initial α C H c e l φ) (A : ℕ → ℝ) : Prop :=
  ∀ k,
    Bounded (domain e) (order k+2) (q l ^ A k * z.re) z.F ∧
    ∀ i < rounds (mass C l), Bounded (domain e) (order k+2)
      (q l ^ A k * z.re * (1/2:ℝ)^i) (slice (z.v i) z.t)

structure InitialJets (z : Initial α C H c e l φ) (m : ℕ) (A B : ℝ) : Prop where
  slow : Bounded (domain e) (m+1) B (rescale z.b z.t (z.lam z.t))
  seed : Bounded (domain e) (m+2) (q l ^ A * z.re) z.F
  steps : ∀ i < rounds (mass C l), Bounded (domain e) (m+2)
    (q l ^ A * z.re * (1/2:ℝ)^i) (slice (z.v i) z.t)

theorem InitialJets.enlarge {A' B' : ℝ} (h : InitialJets z m A B)
    (hA : A ≤ A') (hB : B ≤ B') : InitialJets z m A' B' := by
  have he := mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (q_ge_one l) hA) z.amp
  exact ⟨h.slow.enlarge hB,h.seed.enlarge he,
    fun i hi => (h.steps i hi).enlarge (mul_le_mul_of_nonneg_right he (by positivity))⟩

theorem carrier_jets (a : Parameters) (h : Band.Bump e φ)
    (hT : ∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ T b z) (Ω : ℝ)
    (hA : exponent a.α ≤ A) (m : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ (z : Initial a.α a.C a.H a.c e l φ),
      CarrierPart z Ω p T → ∀ B : ℝ, InitialJets z m A B → InitialBounds z m A B := by
  have hA' : 0 < A := (show 0 < exponent a.α by
    have ha := zero_lt_one.trans a.lower
    unfold exponent
    positivity).trans_le hA
  obtain ⟨Q,hQ⟩ := GraphKernel.signed_profileJet h (m+1+1)
  filter_upwards [carrier_budget hA' Ω a.α Q T (m+1) p,
    room (a.tune 8) (zero_le_one.trans a.strain) hA,
    tendsto_next.eventually_ge_atTop 1,
    tendsto_next.eventually (PacketBudget.power_exp_small 1 0 (-40) a.decay zero_lt_one)]
    with l hc hr hL hμ z hz B hj
  simp only [Real.rpow_zero,one_mul] at hμ
  obtain ⟨ω,r,f,Z,hZ,h₀,h₁,hω,hΩ,hsize,h₂,hre,hD⟩ := hz
  have hroom := hr _ z.frequency
  have hΔ := zero_lt_one.trans_le hroom.width
  have hP := (((LateProfile.Primitive.radius_mono hΔ (Nat.zero_le (rounds (mass a.C l)))).trans
    (LateProfile.Primitive.radius_le_edge hΔ _)).trans_lt hroom.edge).trans_eq hroom.half
  have hpos := Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) (-40)
  have hle := Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num : (-40:ℝ) ≤ 0)
  obtain ⟨hd,hb⟩ := hc (G := packetGrid a.H l) hZ h₀ h₁ hω hΩ hpos hle hT hsize
    h₂ (hre.trans (z.small.trans hμ)) hre hQ hroom.width hP
  refine ⟨hj.slow,hj.seed,hj.steps,_,?_,hb⟩
  intro x y hy
  have he := funext (fun s => hD s y hy)
  rw [he]
  exact hd x y hy

end GsqgSingular.EarlyEnergy.Stream.Joining
