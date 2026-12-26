/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstGraphAt
public import GsqgSingular.CarrierStripUniform

@[expose] public section

/-!
# The simultaneous nonlinear selection on the first strip

The initial constants and the threshold are fixed before the
carrier is specified. All integer frequencies enter the response.
The solution map is continuous on the entire trial space.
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

open FirstProfile Filter
open PacketBudget (coefficientData ballPower degree)
open TrialUpdate (packetRate packetRate_bounds)

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000

theorem first_correction_with_initial {α ε R c : ℝ} {φ : ℝ → ℝ} {p : ℕ}
    (ha : 1 < α) (hu : α < 2) (s : Band.Scales (α-1) R ε) (h : Band.Bump ε φ)
    (hp : degree (ballPower α 5) ≤ p) (d : coefficientData)
    (hd : ∀ i, ∀ j ∈ Carrier.pairs p, 0 ≤ d i j)
    (hc : 0 < c) (C : ℝ) :
    ∃ K : ℕ → ℝ, ∀ᶠ b : ℝ in atTop, ∀ {κ f : ℝ} {u : ℝ → ℂ} {Z : Carrier.Coeff},
      ∀ (a : Choice α R (Scales.L b 0) κ h p d f u Z)
        (hL : 2 ≤ Scales.L b 0) (F : a.torus (a.scale s hL).W s)
        (I : ℕ → ℝ) (B : ℝ) (n : ℕ)
        (g : Choice.Input α b f c C I → a.FieldAt s hL → a.FieldAt s hL),
      a.Exterior s hL I B n g → ∃ z, a.Correction s hL F K g z ∧
        (a.scale s hL).InitialDependence (G := a.GridAt) (ε := ε) (M := 5)
          (a.primary (a.scale s hL).W) z ∧
        (a.scale s hL).Stable (G := a.GridAt) (ε := ε) (M := 5)
          (Choice.expense α b c) K (a.primary (a.scale s hL).W) g z ∧
        ∀ x, (a.scale s hL).Narrow (G := a.GridAt) (ε := ε) (M := 5) (z x) ∧
          (a.scale s hL).BandLimited (G := a.GridAt) (ε := ε) (M := 5) p
            (a.primary (a.scale s hL).W + z x) := by
  have : IsProbabilityMeasure (Band.density φ) := h.probability
  let W : StripProfile α ε φ := ⟨ha,hu,h,s.pos,s.thin⟩
  let U := max 1 (threshold α h)
  have hq : 1 ≤ p := one_le_two.trans ((PacketBudget.degree_ge _).trans hp)
  have hU : 1 ≤ U := le_max_left _ _
  have hhi : threshold α h ≤ U := le_max_right _ _
  obtain ⟨K,hK,hsolver⟩ := WeightedStep.first_jet W s 5
  obtain ⟨E,hdyn⟩ := Carrier.Lift.uniform_dynamics α U h 5 hq hd
  have ht : Tendsto (fun b : ℝ => Scales.L b 0) atTop atTop := by
    simpa only [Scales.L_zero] using Real.tendsto_exp_atTop
  have hready := Scale.ready_eventually (plane ha hu s h) (bottom α h) U K E p d
  have hr := (packetRate_bounds (zero_lt_one.trans ha) hc).1
  have hμ := Scale.exp_margin (ballPower α 5) (by positivity : 0 < 7 * packetRate α c)
  refine ⟨Scale.tracePrice W s,?_⟩
  filter_upwards [ht.eventually hsolver,ht.eventually hdyn,ht.eventually hready,
    ht.eventually hμ] with b hs he hR hy
  intro κ f u Z a hL F I B n g hg
  have hpos := Scales.L_pos b 0
  have hscale := a.tuned.1
  rw [(Carrier.Lift.clock_powers hpos).1,inv_pow,← one_div] at hscale
  obtain ⟨A,hA,heq,hdif,hbar,ho,hf₀,h₀,hst⟩ :=
    hs (P := 1) ⟨le_rfl,one_le_pow₀ (one_le_two.trans hL)⟩ hscale
  have hduty := he a.carrier a.region a.resolves a.mode a.entries (a.band.2.trans hhi)
    (S := Scales.T b) (h := (Scales.T_pos b).le) a.count
    (V := (a.scale s hL).W) (r := carrierAmplitude (Scales.L b 0) f)
    (fun _ => rfl) (a.scale_radius s hL hhi) (fun _ => rfl)
    (amplitude_growth_real hpos (Scales.T_pos b).le f)
    (amplitude_scale f (a.pos s) hpos)
  exact correction_at a s hL W F hg hK.le hp hd hU hhi hR hy hduty
    (F := A) hA heq hdif hbar ho hf₀ h₀ hst

theorem first_correction {α ε R c : ℝ} {φ : ℝ → ℝ} {p : ℕ}
    (ha : 1 < α) (hu : α < 2) (s : Band.Scales (α-1) R ε) (h : Band.Bump ε φ)
    (hp : degree (ballPower α 5) ≤ p) (d : coefficientData)
    (hd : ∀ i, ∀ j ∈ Carrier.pairs p, 0 ≤ d i j)
    (hc : 0 < c) (C : ℝ) :
    ∃ K : ℕ → ℝ, ∀ᶠ b : ℝ in atTop, ∀ {κ f : ℝ} {u : ℝ → ℂ} {Z : Carrier.Coeff},
      ∀ (a : Choice α R (Scales.L b 0) κ h p d f u Z)
        (hL : 2 ≤ Scales.L b 0) (F : a.torus (a.scale s hL).W s)
        (I : ℕ → ℝ) (B : ℝ) (n : ℕ)
        (g : Choice.Input α b f c C I → a.FieldAt s hL → a.FieldAt s hL),
      a.Exterior s hL I B n g → ∃ z, a.Correction s hL F K g z := by
  obtain ⟨K,hK⟩ := first_correction_with_initial ha hu s h hp d hd hc C
  refine ⟨K,?_⟩
  filter_upwards [hK] with b h₀
  intro κ f u Z a hL F I B n g hg
  obtain ⟨z,hz,_⟩ := h₀ a hL F I B n g hg
  exact ⟨z,hz⟩

end GsqgSingular.FirstGraph
