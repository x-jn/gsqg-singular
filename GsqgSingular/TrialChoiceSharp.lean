/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialChoiceSharpUpper
public import GsqgSingular.WeightedStepGain

@[expose] public section

/-! # Sharp least logarithmic gain for the selected moving strip -/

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

variable (W : Frozen w σ p M m b c E B ρ c₀ d C H D C₂ C₁ CQ L)

/-- Uniform in all the waves selected at one scale. The set whose infimum
is taken is proved nonempty and bounded below. -/
theorem sharp_bounds (w : StripProfile α ε φ) (σ : Band.Scales (α-1) R ε)
    (M : ℕ) (hd : 0 < d) (hc : c₀ ∈ Ioc (0:ℝ) 1) (hE : 3 ≤ E)
    {u v : ℝ} (hu : u < 2*c₀) (hv : 2*c₀ < v) :
    ∀ᶠ L : ℝ in atTop, ∀ {p m b c : ℕ} {B ρ C : ℝ}
      {H : ℕ → ℝ} {D : coefficientData} {C₂ C₁ CQ : ℕ → ℕ → ℝ}
      (W : Frozen w σ p M m b c E B ρ c₀ d C H D C₂ C₁ CQ L),
      (logarithmicGains W).Nonempty ∧ BddBelow (logarithmicGains W) ∧
      sInf (logarithmicGains W) ∈ Icc u v := by

  obtain ⟨V,hV,hp⟩ := projection_budget w σ
  filter_upwards [eventually_price α M E hd hu,
    WeightedStep.affine_gain σ w.bump.profile hE (le_refl (2:ℝ)),
    eventually_ge_atTop (4 * V * Real.exp (Band.kc (density φ) (α-1) 0)),
    scaleQ_large 41,scale_vs_exp 1 (sub_pos.mpr hv)]
      with L hcost haff hL hQ hq
  intro p m b c B ρ C H D C₂ C₁ CQ W
  obtain ⟨k,hprice,hsmall,hu'⟩ := hcost
  have hlo := W.rate_lower hd hprice hsmall hu'
  obtain ⟨A,hs,hf,hr,_,_,hDual⟩ := haff W.tuned W.unit W.mode hc
  rw [Real.rpow_one] at hq
  obtain ⟨r,hr',hup⟩ := W.rate_upper hd hsmall hV (hp W.large W.tuned W.unit W.mode)
    hL (hQ.trans hq) A hf hr hs hDual
  have hb : BddBelow (logarithmicGains W) := ⟨u,hlo⟩
  have hn : (logarithmicGains W).Nonempty := ⟨r,hr'⟩
  exact ⟨hn,hb,le_csInf hn hlo,(csInf_le hb hr').trans hup⟩


/-- The asymptotically sharp minimum is realized as a limit of infima for every admissible exponent. -/
theorem sharp_minimum (ha : 1 < α) (hu : α < 2) :
    ∃ (R ε : ℝ) (φ : ℝ → ℝ) (w : StripProfile α ε φ) (σ : Band.Scales (α-1) R ε),
    have _hprob := w.bump.probability
    ∃ d > 0, ∃ H : ℕ → ℝ, ∀ (M m p : ℕ), 1 ≤ p →
    ∀ E : ℝ, 3 ≤ E → ∀ c₀ ∈ Ioc (0:ℝ) 1,

    ∃ (b c : ℕ) (D : coefficientData) (C₂ C₁ CQ : ℕ → ℕ → ℝ) (C : ℝ),
      0 < C ∧
      (∀ᶠ L : ℝ in atTop, Nonempty (Frozen w σ p M m b c E 1 0 c₀ d C H D C₂ C₁ CQ L)) ∧
      ∀ u v : ℝ, u < 2*c₀ → 2*c₀ < v → ∀ᶠ L : ℝ in atTop,
      ∀ W : Frozen w σ p M m b c E 1 0 c₀ d C H D C₂ C₁ CQ L,
      (logarithmicGains W).Nonempty ∧ BddBelow (logarithmicGains W) ∧
      sInf (logarithmicGains W) ∈ Icc u v := by
  obtain ⟨R,ε,φ,σ,h,_⟩ := profile ha hu
  let w : StripProfile α ε φ := ⟨ha,hu,h,σ.pos,σ.thin⟩
  have _hprob := h.probability
  obtain ⟨d,hd,H,hf⟩ := frozen w σ
  refine ⟨R,ε,φ,w,σ,d,hd,H,?_⟩
  intro M m p hp E hE c₀ hc
  let b := 30*⌈E⌉₊+200
  let c := WeightedStep.movingFloor α E m b
  obtain ⟨D,C₂,C₁,CQ,C,_,hC,hW⟩ :=
    hf M m b c hp (le_refl (1:ℝ)) (le_refl (0:ℝ)) E hc le_rfl le_rfl
  refine ⟨b,c,D,C₂,C₁,CQ,C,hC,hW,?_⟩
  intro u v hu' hv
  filter_upwards [sharp_bounds w σ M hd hc hE hu' hv] with L hL
  exact fun W => hL W

end GsqgSingular.TrialChoice
