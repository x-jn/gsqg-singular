/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstGraphData
public import GsqgSingular.FirstGraphResolved

@[expose] public section

/-!
# The first correction for any trial satisfying the concrete estimates
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.FirstGraph
open Horizontal Horizontal.VerticalJet Propagator WeightedStep GraphLevel GraphLevel.ErrorMode
open Horizontal.Capped (Grid)

open FirstProfile FirstScale Filter
open PacketBudget (coefficientData ballPower loss degree)
open Carrier.Lift (Spatial Dynamics)
open scoped Topology

variable {α ε ρ κ f b c C U : ℝ} {φ : ℝ → ℝ} {h : Band.Bump ε φ}
    {q : ℕ} {d : coefficientData} {u : ℝ → ℂ} {Z : Carrier.Coeff}
    (a : Choice α ρ (Scales.L b 0) κ h q d f u Z)
    (σ : Band.Scales (α-1) ρ ε) (hL : 2 ≤ Scales.L b 0)
    {I : ℕ → ℝ} {B : ℝ} {n : ℕ}
    {g : Choice.Input α b f c C I → a.FieldAt σ hL → a.FieldAt σ hL}

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000

open Hyperplane (Schedule)
open Band (density)

variable [IsProbabilityMeasure (density φ)]

set_option maxHeartbeats 4000000 in
theorem correction_at (W : StripProfile α ε φ)
    (R : a.torus (a.scale σ hL).W σ) (hg : a.Exterior σ hL I B n g)
    {K E : ℝ} (hK : 0 ≤ K)
    (hp : degree (ballPower α 5) ≤ q)
    (hd : ∀ j, ∀ i ∈ Carrier.pairs q, 0 ≤ d j i)
    (hU : 1 ≤ U) (hu : threshold α h ≤ U)
    (hready : Scale.Ready (plane W.lower W.upper σ h) (bottom α h) U K E q d (Scales.L b 0))
    (hy : Choice.expense α b c ≤ (Scales.L b 0 ^ (-ballPower α 5))^2)
    (hdyn : ‖a.primary (a.scale σ hL).W‖ ≤ 1/32 →
      Dynamics (a.scale σ hL).W a.count (Scales.T_pos b).le 5 a.carrier a.region
        (carrierAmplitude (Scales.L b 0) f) U E)
    {F : (a.scale σ hL).Modes (domain ε) 5}
    (hF : (a.scale σ hL).Estimates (energyMap W σ 5) K F)
    (heq : ∀ k N, IsResponse W
      (Schedule.frozen (-Scales.T b) 0 f 0 (a.pos σ).le le_rfl) k N (F k N))
    (hdif : ∀ k v u, F k (v-u) = F k v - F k u)
    (hbar : ∀ k v, F (-k) (barPath v) = barPath (F k v))
    (ho : ∀ k v, EvenPotential v → OddCoefficient (F k v))
    (hf₀ : ∀ v, F 0 v = 0)
    (h₀ : ∀ k v, 7/2 < |k| → WeightedStep.extend (F k v) (-Scales.T b) = 0)
    (hst : ∀ n k v, SmoothTrace W (firstTraceCost W σ n) n
      (WeightedStep.extend (F k v) (-Scales.T b))) :
    ∃ z, a.Correction σ hL R (Scale.tracePrice W σ) g z ∧
      (a.scale σ hL).InitialDependence (G := a.GridAt) (ε := ε) (M := 5)
        (a.primary (a.scale σ hL).W) z ∧
      (a.scale σ hL).Stable (G := a.GridAt) (ε := ε) (M := 5)
        (Choice.expense α b c) (Scale.tracePrice W σ) (a.primary (a.scale σ hL).W) g z ∧
      ∀ x, (a.scale σ hL).Narrow (G := a.GridAt) (ε := ε) (M := 5) (z x) ∧
        (a.scale σ hL).BandLimited (G := a.GridAt) (ε := ε) (M := 5) q
          (a.primary (a.scale σ hL).W + z x) := by
  let L := Scales.L b 0
  let p := a.scale σ hL
  let D := onTorus σ h a.period
  let r := carrierAmplitude L f
  let G := a.GridAt
  let w := a.primary p.W
  let e := a.omitted p.W R
  have hlo := bottom_pos σ h
  have hl := one_le_two.trans hL
  have hq : 1 ≤ q := one_le_two.trans ((PacketBudget.degree_ge _).trans hp)
  obtain ⟨hlg,hκ,hlow,hsrc,hQ,hP,hE,hA,hV,hT⟩ := hready
  have hsp := trial_spatial a σ hL hq hd hU hu
  obtain ⟨hw,how⟩ := p.cap_carrier a.carrier.regular r G 5 hA hlg hsp
  obtain ⟨hvh,ht⟩ := p.cap_slope a.carrier.regular r G D hlo a.band.1
    (zero_le_one.trans hU) (cost_nonneg 5 K 1) hV hlg hT hsp
  obtain ⟨hee,he⟩ := trial_defect a σ hL R hp hE (hdyn (hw.trans (by norm_num)))
  obtain ⟨hgw,hg',heg,hcg⟩ := exterior_inputs a σ hL hg
  have hk : (5:ℝ) + 1 ≤ p.L := le_trans (by norm_num) hlg
  have htime : p.T ≤ p.L^41 := pow_le_pow_right₀ hl (by decide : 40 ≤ 41)
  have h₁ := p.carrier_higher a.carrier.regular r G 5 1
  have hv := p.carrier_higher a.carrier.regular r G 5 q
  have ha := p.carrier_harmonic a.carrier.regular r σ.pos σ.thin G (2*5+1)
  have hx : 1 ≤ L^(loss α 5 + 1) :=
    Real.one_le_rpow hl (add_nonneg (PacketBudget.loss_nonneg _ _) zero_le_one)
  have hb := (Real.rpow_pos_of_pos (Scales.L_pos b 0) (-ballPower α 5)).le
  have hs := Scale.reserve hlg (PacketBudget.loss_nonneg α 5)
    (show ballPower α 5 = _ from rfl)
  have hlow' := Scale.first_lower α hL (a.pos σ) (a.band.2.trans hu) hlow
  have hsrc' := p.source_margin hlo a.band.1 (Real.sqrt_nonneg 2) 5 rfl hsrc
  have hP' := Scale.period_cost σ h a.period hl (a.pos σ) (a.band.2.trans hu) a.count hP
  obtain ⟨z,hz,hmass,hreal,hodd,hjets,hcont,hcomp,hnarrow,hflow⟩ :=
    p.lattice_result (G := G) (D := D) R W σ rfl rfl rfl
      (by decide : 4+1 ≤ 5) hk htime (Scale.first_traceCost α hL (a.pos σ))
      hK hF heq hdif hbar ho hf₀ h₀ hst w e g ha h₁ hv hw hvh how hee he
      (Real.exp_pos _).le hy hgw hg' heg hcg hx hb hs hκ hlow' hsrc' hQ hP' ht
  exact ⟨z,⟨hz,hmass,hreal,hodd,hjets,hflow⟩,hcont,hcomp,
    fun x => ⟨hnarrow x,p.carrier_band a.carrier a.region a.resolves r (hnarrow x)⟩⟩

end GsqgSingular.FirstGraph
