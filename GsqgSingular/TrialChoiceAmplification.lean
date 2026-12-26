/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialChoiceGain
public import GsqgSingular.WeightedStepClock
public import GsqgSingular.TrialChoiceSchedule

@[expose] public section

/-! # Moving waves with exponential gain and a simultaneous inhomogeneous solver -/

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

/-- The coefficient path can be fixed to have affine strictly decreasing shear.
The growth assertion also applies to any of the other admissible motions
sharing the prescribed terminal frequency and clock rate. -/
def Gain (k : ℝ) (A : Motion L E) : Prop :=
  (∃ F, A.Solver w σ m b c C W.proj W.dir F) ∧
  ∃ X : ℝ → FullGraph (density φ),
    A.schedule.GraphPrincipal σ w.bump.profile zero_le_one
      (principalProjection W.x W.y) (modeTerminal W.x W.y)
      (graphMap σ w.bump.profile (W.z • growing W.x W.y)) ((L^78)⁻¹) X ∧
    Principal.Lifted w A W.u X ∧
    0 < ‖X A.s‖ ∧
    ‖X A.s‖ ≤ Real.sqrt 2 * ((L^78)⁻¹ * Real.exp (-(k*L))) ∧
    Real.sqrt 2 * ((L^78)⁻¹ * (d/2)) ≤ ‖X 0‖ ∧
    d/2 * Real.exp (k*L) ≤ ‖X 0‖ / ‖X A.s‖

theorem Frozen.gain {k : ℝ} (hprice :
      scaleQ L ^ waveDegree α M ⌈E⌉₊ ≤ Real.exp ((2*c₀-k)*L))
    (hd : scaleQ L ^ (-(1/4):ℝ) ≤ d/2) (hd' : 0 < d)
    (A : Motion L E) (hl : A.f = W.l) (hc : A.c₀ = c₀) :
    Gain W k A := by

  obtain ⟨X,hX,hU,hpos,hfirst,hlast⟩ := W.amplified hprice A hl hc hd hd'
  refine ⟨W.solvers A hl,X,hX,hU,hpos,hfirst,hlast,(le_div_iff₀ hpos).mpr ?_⟩
  refine (mul_le_mul_of_nonneg_left hfirst (show 0 ≤ d/2 * Real.exp (k*L) by
    positivity)).trans (le_trans ?_ hlast)
  exact le_of_eq (by rw [Real.exp_neg]; field_simp)

def Exhibited (k : ℝ) : Prop :=
  (∃ A : Motion L E, A.s = -3 * duration c₀ W.l L ∧ A.f = W.l ∧ A.c₀ = c₀ ∧
      A.lam = (fun _ => W.l) ∧ A.B = WeightedStep.affineShear (scaleQ L) ∧
      Gain W k A) ∧
    ∀ A : Motion L E, A.f = W.l → A.c₀ = c₀ → Gain W k A

/-- One profile and one lower bound on the terminal mode. Every vertical
order, every fixed clock exponent and every speed k below twice the rate
are allowed, with a scale threshold depending on those choices. -/
theorem amplification (ha : 1 < α) (hu : α < 2) :
    ∃ (R ε : ℝ) (φ : ℝ → ℝ) (w : StripProfile α ε φ) (σ : Band.Scales (α-1) R ε),
    have _hprob := w.bump.probability
    ∃ d > 0, ∃ H : ℕ → ℝ, ∀ (M m p : ℕ), 1 ≤ p →
    ∀ E : ℝ, 3 ≤ E → ∀ c₀ ∈ Ioc (0:ℝ) 1,

    ∃ (b c : ℕ) (D : coefficientData) (C₂ C₁ CQ : ℕ → ℕ → ℝ) (C : ℝ),
      0 < C ∧ ∀ k : ℝ, k < 2*c₀ → ∀ᶠ L : ℝ in atTop,
      ∃ W : Frozen w σ p M m b c E 1 0 c₀ d C H D C₂ C₁ CQ L, Exhibited W k := by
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
  refine ⟨b,c,D,C₂,C₁,CQ,C,hC,?_⟩
  intro k hk

  have hlim := (tendsto_rpow_neg_atTop (show (0:ℝ)<1/4 by norm_num)).comp scaleQ_tendsto
  filter_upwards [hW,WeightedStep.affine_large σ h.profile hE,
    hlim.eventually (gt_mem_nhds (half_pos hd)),
    scale_vs_exp (waveDegree α M ⌈E⌉₊ : ℝ) (sub_pos.mpr hk)]
      with L hW haff hsmall hprice
  obtain ⟨W⟩ := hW
  rw [Real.rpow_natCast] at hprice
  have hg := W.gain hprice (le_of_lt hsmall) hd
  let A : Motion L E := ⟨-3*duration c₀ W.l L,c₀,W.l,(fun _ => W.l),
    WeightedStep.affineShear (scaleQ L),W.large,hc,W.tuned.pos σ h.profile,haff W.tuned hc⟩
  exact ⟨W,⟨A,rfl,rfl,rfl,rfl,rfl,hg A rfl rfl⟩,hg⟩

end GsqgSingular.TrialChoice
