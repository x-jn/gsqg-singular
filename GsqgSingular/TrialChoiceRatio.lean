/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialChoiceDistortion
public import GsqgSingular.TrialChoiceAmplification

@[expose] public section

/-! # Relating the principal amplification to the normal evolution -/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.TrialChoice

/-- Cross multiplication keeps the two small relative errors separate. -/
theorem gain_product {x y p z r u n G δ η : ℝ} (hx : 0 < x) (hp : 0 ≤ p)
    (hn : 0 < n) (hδ : δ ∈ Icc (0:ℝ) 1)
    (hstart : x * p * z = r * u * n)
    (hfinish : |y - r * u| ≤ δ * (r*u))
    (he : (1-η)*(G*n) ≤ z ∧ z ≤ (1+η)*(G*n)) :
    (1-δ)*(1-η)*(p*G) ≤ y/x ∧ y/x ≤ (1+δ)*(1+η)*(p*G) := by
  have h₀ := (abs_le.mp hfinish)
  have hlow : (1-δ)*(r*u) ≤ y := by linarith only [h₀.1]
  have hhigh : y ≤ (1+δ)*(r*u) := by linarith only [h₀.2]
  have hm : 0 ≤ x*p := mul_nonneg hx.le hp
  have hD : 0 ≤ 1-δ := sub_nonneg.mpr hδ.2
  have hD' : 0 ≤ 1+δ := add_nonneg zero_le_one hδ.1
  constructor
  · apply (le_div_iff₀ hx).mpr
    apply le_of_mul_le_mul_right _ hn
    calc
      _ = (1-δ)*(x*p*((1-η)*(G*n))) := by ring
      _ ≤ (1-δ)*(x*p*z) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he.1 hm) hD
      _ = (1-δ)*(r*u)*n := by rw [hstart]; ring
      _ ≤ y*n := mul_le_mul_of_nonneg_right hlow hn.le
  · apply (div_le_iff₀ hx).mpr
    apply le_of_mul_le_mul_right _ hn
    calc
      _ ≤ (1+δ)*(r*u)*n := mul_le_mul_of_nonneg_right hhigh hn.le
      _ = (1+δ)*(x*p*z) := by rw [hstart]; ring
      _ ≤ (1+δ)*(x*p*((1+η)*(G*n))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he.2 hm) hD'
      _ = _ := by ring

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

variable (W : Frozen w σ p M m b c E B ρ c₀ d C H D C₂ C₁ CQ L)

def terminalRatio (d L : ℝ) : ℝ := scaleQ L ^ (-(1/4):ℝ) / d

def dualRatio (L : ℝ) : ℝ := (scaleQ L ^ 2)⁻¹

def normalFactor (W : Frozen w σ p M m b c E B ρ c₀ d C H D C₂ C₁ CQ L)
    (A : Motion L E) : ℝ := Real.exp ((W.l * scaleMu L)*|A.s|)

def GoodDual (W : Frozen w σ p M m b c E B ρ c₀ d C H D C₂ C₁ CQ L)
    (A : Motion L E) : Prop :=
  let S := A.schedule.evolution σ w.bump.profile zero_le_one
  let Y := modeTerminal W.x W.y
  let Z := normalFactor W A * ‖Y‖
  (1-dualRatio L)*Z ≤ ‖S.auxiliary Y A.s‖ ∧
    ‖S.auxiliary Y A.s‖ ≤ (1+dualRatio L)*Z

theorem Frozen.ratio (hd : 0 < d)
    (hQ : scaleQ L ^ (-(1/4):ℝ) ≤ d) (A : Motion L E)
    (h : GoodDual W A) {X : ℝ → FullGraph (density φ)}
    (hX : A.schedule.GraphPrincipal σ w.bump.profile zero_le_one
      (principalProjection W.x W.y) (modeTerminal W.x W.y)
      (graphMap σ w.bump.profile (W.z • growing W.x W.y)) ((L^78)⁻¹) X)
    (hU : Principal.Lifted w A W.u X) (hx : 0 < ‖X A.s‖) :
    let G := ‖principalProjection W.x W.y‖ * normalFactor W A
    (1-terminalRatio d L)*(1-dualRatio L)*G ≤ ‖X 0‖/‖X A.s‖ ∧
    ‖X 0‖/‖X A.s‖ ≤ (1+terminalRatio d L)*(1+dualRatio L)*G := by
  have hL := A.positive
  have hq := scaleQ_pos L
  have hδ : terminalRatio d L ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (by positivity) hd.le,(div_le_one hd).mpr hQ⟩
  have hx' : W.x ≠ 0 := by
    intro he
    have hu := W.unit
    simp [he] at hu
  have hm : Real.sqrt 2 * d ≤ ‖w.embed M W.u‖ := by rw [W.start]; exact W.lower
  refine gain_product hx (norm_nonneg _) (norm_pos_iff.mpr (modeTerminal_ne hx' W.y))
    hδ (W.initial_size A hX) ?_ h

  refine (W.terminal_error A hU).trans ?_
  calc
    _ = terminalRatio d L * ((L^78)⁻¹ * (Real.sqrt 2 * d)) := by
      unfold terminalRatio
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (by positivity)) hδ.1

end GsqgSingular.TrialChoice
