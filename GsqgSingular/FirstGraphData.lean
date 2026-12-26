/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstGraphThreshold
public import GsqgSingular.FirstProfileTrialOutput

@[expose] public section

/-!
# The exact exterior map and the finite first carrier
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

theorem exterior_inputs (hg : a.Exterior σ hL I B n g) :
    let p := a.scale σ hL
    let G := a.GridAt
    let μ := Choice.expense α b c
    (∀ x u, ‖u‖ ≤ 1/32 → ‖g x u‖ ≤ μ) ∧
    (∀ x u v, ‖u‖ ≤ 1/32 → ‖v‖ ≤ 1/32 → ‖g x u - g x v‖ ≤ μ * ‖u-v‖) ∧
    (∀ x u, ‖u‖ ≤ 1/32 → u ∈ p.symmetric (-1) G ε 5 → g x u ∈ p.symmetric 1 G ε 5) ∧
    (∀ u, ‖u‖ ≤ 1/32 → Continuous fun x => g x u) := by
  intro p G μ
  obtain ⟨hb,hd,hc,he,ht⟩ := hg
  refine ⟨fun x u hu => (hb x u hu).2,hd,?_,?_⟩
  · intro x u hu hodd
    obtain ⟨hh,ho⟩ := (p.odd_iff (G := G) (ε := ε) (M := 5)).mp hodd
    exact (p.even_iff (G := G) (ε := ε) (M := 5)).mpr
      ⟨(ht x u hu hh).1,fun t => he x u hu t (ho t)⟩
  · intro u hu
    rw [continuous_iff_continuousAt]
    intro x
    rw [Metric.continuousAt_iff']
    intro δ hδ
    filter_upwards [hc x δ hδ] with y hy
    rw [dist_eq_norm]
    exact hy u hu

theorem amplitude_scale (f : ℝ) (hf : 0 < f) {L : ℝ} (hL : 0 < L) :
    ∀ t, |carrierAmplitude L f t| ≤ L^(-78:ℝ) :=
  fun t => (amplitude_bound hL hf t).trans_eq (first_freq hL).symm

theorem trial_spatial (hq : 1 ≤ q) (hd : ∀ j, ∀ i ∈ Carrier.pairs q, 0 ≤ d j i)
    (hU : 1 ≤ U) (hu : threshold α h ≤ U) :
    Spatial (a.scale σ hL).W a.count (Scales.T_pos b).le a.carrier.regular
      (carrierAmplitude (Scales.L b 0) f) u U (Scales.L b 0) q d := by
  exact Carrier.Lift.first_spatial a.count (a.scale σ hL).W (Scales.T_pos b).le
    a.carrier a.region a.resolves a.mode hq hd a.entries hU (one_le_two.trans hL)
    (fun _ => a.band.2.trans hu) (a.scale_radius σ hL hu) (fun _ => rfl)
    (amplitude_scale _ (a.pos σ) (Scales.L_pos b 0))

theorem trial_defect {E : ℝ} (R : a.torus (a.scale σ hL).W σ)
    (hp : degree (ballPower α 5) ≤ q) (hE : Carrier.Lift.errorCost U 5 E ≤ Scales.L b 0)
    (hdyn : Dynamics (a.scale σ hL).W a.count (Scales.T_pos b).le 5 a.carrier
      a.region (carrierAmplitude (Scales.L b 0) f) U E) :
    let p := a.scale σ hL
    let e := a.omitted p.W R
    e ∈ p.symmetric 1 a.GridAt ε 5 ∧ ‖e‖ ≤ (Scales.L b 0 ^ (-ballPower α 5))^2 := by
  intro p e
  obtain ⟨_,hh,he,hb,_⟩ := hdyn.2 _ R.plane rfl rfl rfl rfl
  refine ⟨p.symmetric_of_reflected hh he,?_⟩
  rw [← Carrier.Lift.loss_eq (Scales.L_pos b 0)] at hb
  exact hb.trans (Scale.degree_margin (PacketBudget.ballPower_ge α 5) hp
    (one_le_two.trans hL) hE)

end GsqgSingular.FirstGraph
