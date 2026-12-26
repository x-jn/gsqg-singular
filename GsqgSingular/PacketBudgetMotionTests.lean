/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetMotionEstimate
public import GsqgSingular.PacketBudgetSourcePrice
public import GsqgSingular.LateGraphObserve

@[expose] public section

/-!
# Testing the extracted residual at a fixed jet order

The clock can be chosen before the jet order. The physical observation
below is the Hilbert component supplied by the strip profile.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Set
open LateIteration (Tracked)
open Horizontal Horizontal.Capped Horizontal.VerticalJet StripTimes Filter
open LateGraph (Motion Moving eta)
open LateGraph.Moving.Stretch (finiteKernel)
open PreparedYoung.Packet (series)
open Carrier.Lift.Allowance (shellPath)
open LateStart (localized pureWave pureTail)
open PV.Convolution (taper)
open Propagator (StripProfile signedProfile)
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1600000

variable {l α ε H C E c Q Ω δ : ℝ} {m p : ℕ} {φ : ℝ → ℝ}
    {Z : Carrier.Coeff} {D : coefficientData}

variable {ω a R : ℝ} {w : StripProfile α ε φ} {hm : 0 < m}
    {hQ : GraphKernel.ProfileJet ε m (signedProfile φ) Q}
    {hZ : ∀ i k, Carrier.Regular ε (Z i k)}

theorem residual_tests (w : StripProfile α ε φ) (hm : 0 < m)
    (hQ : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
    (hH : 0 ≤ H) (hC : 0 ≤ C) (hR : 0 < R)
    (hc : 0 < c) (hδ : 0 < δ) (E : ℝ) (hp : 1 ≤ p)
    (hD : ∀ a, ∀ z ∈ Carrier.pairs p, 0 ≤ D a z)
    (V c₀ ρ B : ℝ) (C₂ C₁ CQ : ℕ → ℕ → ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ (ω : ℝ) (f : ℝ → ℂ) (Z : Carrier.Coeff),
      ω ∈ Icc δ R →
      Carrier.WaveAt α ε R ρ B (nextScale l) V c₀ φ w.bump p D C₂ C₁ CQ ω f Z →
      ∃ hZ : ∀ i k, Carrier.Regular ε (Z i k), ResidualAt w hm hQ l H C E c ω p hZ := by
  have h := residual_identity w hm hQ hH hC hR hc hδ E hp hD
  filter_upwards [h] with l hh ω f Z hband hsol
  obtain ⟨H₀,_,_,_,_,_,_,_,hres,hZ,hsize,_,_,hreal,_⟩ := hsol
  refine ⟨hZ.regular,?_⟩
  intro A hf hc'
  subst ω
  exact hh A hc' hband.1 hband.2 f Z hZ H₀ hres hsize hreal

theorem ResidualAt.on_cuts
    (hr : ResidualAt w hm hQ l H C E c ω p hZ)
    (ht : TrackedAt.{0} l α ε H C E c ω m p φ taper Z)
    (A : Motion (nextScale l) E) (hf : A.f = ω) (hc : c ≤ A.c₀)
    (s : Band.Scales (α-1) R ε) (n : ℕ) {v : ℝ}
    (hprice : ∀ P : Moving, P.r₀ = start l → P.D ≤ q l ^ WeightedStep.earlyExp E n →
      P.yCost m * (2 * epsilon l^3) ≤ v) :
    let M := submotion A α
    ∀ j : ℕ,
      ∃! U : ∀ x, LayerWork ((M x).clock α n j) l H C ε m,
        Tracked (Icc A.s 0) U ∧
        ∀ x, IsResidual w hm hQ H C p hZ (M x) n j (U x) ∧
          ((M x).clock α n j).Y (LateGraph.observation w s m) (U x) ≤ v := by
  intro M j
  obtain ⟨U,hu,hU⟩ := hr.tracked ht (submotion_parametric A α)
    (fun _ => hf) (fun _ => hc) n j
  refine ⟨U,⟨hu,?_⟩,?_⟩
  · intro x
    let P := (M x).clock α n j
    have hp := hprice P (motion_start (M x) α n j) le_rfl
    exact ⟨hU x,(P.Y_upper (LateGraph.observation w s m) (U x)).trans
      ((mul_le_mul_of_nonneg_left (hU x).1 (P.yCost_pos m).le).trans hp)⟩
  · intro V hv
    funext x
    exact residual_unique (hv.2 x).1.2.2 (hU x).2.2

end GsqgSingular.PacketBudget
