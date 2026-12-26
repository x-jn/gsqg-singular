/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstGraphBounds
public import GsqgSingular.FirstGraphFinal

@[expose] public section

/-!
# The periodic first strip with the physical exterior

The parameters are chosen on the real first lattice. At each scale
the graph, all its derivative bounds and the exact physical equation
use the same carrier and the same unknown.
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
open PacketBudget (coefficientData ballPower degree)
open Carrier.Lift (tailCost)
open scoped Topology

variable {α ε R κ f b c C U : ℝ} {φ : ℝ → ℝ} {h : Band.Bump ε φ}
    {q : ℕ} {d : coefficientData} {u : ℝ → ℂ} {Z : Carrier.Coeff}

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000

def Realized (a : Choice α R (Scales.L b 0) κ h q d f u Z)
    (σ : Band.Scales (α-1) R ε) (hL : 2 ≤ Scales.L b 0)
    (U c C : ℝ) (K I : ℕ → ℝ) (B : ℝ) (n : ℕ) : Prop :=
  let p := a.scale σ hL
  let w := a.primary p.W
  let L := Scales.L b 0
  let δ := width α L f
  let A := priceAt (plane a.period.ha a.period.hb σ h) (sizePrice U d)
  let X := Choice.Input α b f c C I
  let Y := a.FieldAt σ hL
  let r : X → Path := TrialYoung.initialData a.period.ha a.period.hb.le B n (1/16)
  ∃ (F : a.torus p.W σ) (g : X → Y → Y) (z : X → Y),
    a.Exterior σ hL I B n g ∧ a.Correction σ hL F K g z ∧
    p.InitialDependence (G := a.GridAt) (ε := ε) (M := 5) w z ∧
    p.Stable (G := a.GridAt) (ε := ε) (M := 5) (Choice.expense α b c) K w g z ∧
    ∀ x,
      let V := restored (Scales.T_pos b).le (w+z x)
      GraphData α L (height α L f) δ f ε A (2^5) (waveCount α L)
        (selectedTrace α f U L 5 q d K) φ u (r x) V ∧
      Accuracy ε L f A u V ∧
      p.Narrow (G := a.GridAt) (ε := ε) (M := 5) (z x) ∧
      p.BandLimited (G := a.GridAt) (ε := ε) (M := 5) q (w+z x) ∧
      ∀ η > 0, ∀ᶠ y in 𝓝 x, ∀ s ∈ Icc (-Scales.T b) 0,
        Estimates.Bounded (Estimates.domain ε) 5 η
          (Estimates.rescale (restored (Scales.T_pos b).le (w+z y)) s f -
           Estimates.rescale V s f)

theorem first_strip (ha : 1 < α) (hu : α < 2) (σ : Band.Scales (α-1) R ε)
    (h : Band.Bump ε φ) (hp : degree (ballPower α 5) ≤ q) :
    let U := max 1 (threshold α h)
    ∃ (κ : ℝ) (d : coefficientData), 0 < κ ∧
    ∀ c : ℝ, 0 < c → ∀ C : ℝ,
    ∃ K : ℕ → ℝ, ∀ᶠ b : ℝ in atTop,
      ∃ (hL : 2 ≤ Scales.L b 0) (f : ℝ) (u : ℝ → ℂ) (Z : Carrier.Coeff)
        (a : Choice α R (Scales.L b 0) κ h q d f u Z),
        ∀ (I : ℕ → ℝ) (B : ℝ) (n : ℕ), Realized a σ hL U c C K I B n := by
  intro U
  have hq := one_le_two.trans ((PacketBudget.degree_ge _).trans hp)
  obtain ⟨κ,d,hκ,hd,hbasis⟩ := basis ha hu σ h hq
  refine ⟨κ,d,hκ,?_⟩
  intro c hc C
  obtain ⟨K,hK⟩ := first_correction_with_initial ha hu σ h hp d hd hc C
  refine ⟨K,?_⟩
  have h₁ : 1 ≤ U := le_max_left _ _
  have h₂ : threshold α h ≤ U := le_max_right _ _
  have ht : Tendsto (fun b : ℝ => Scales.L b 0) atTop atTop := by
    simpa only [Scales.L_zero] using Real.tendsto_exp_atTop
  let S := tailCost U U q d 5 + (1+U)^5
  filter_upwards [hbasis,hK,trial_exterior ha hu σ h hc C,source_small ha hc,
    ht.eventually_ge_atTop 2,ht.eventually (eventual_strip_small (sizePrice U d)),
    ht.eventually_ge_atTop S,ht.eventually_ge_atTop (2^5*S)] with b hb hk hfield hμ hL hs htail ht'
  obtain ⟨f,u,Z,a⟩ := hb
  obtain ⟨F⟩ := a.response_exists σ hL
  refine ⟨hL,f,u,Z,a,?_⟩
  intro I B n
  obtain ⟨g,hg⟩ := hfield a hL I B n
  obtain ⟨z,hz,hi,hv,hband⟩ := hk a hL F I B n g hg
  have hdata := actual a σ hL h₁ h₂ hq hd hs htail ht' hμ hg hz
  let p := a.scale σ hL
  let w := a.primary p.W
  refine ⟨F,g,z,hg,hz,hi,hv,?_⟩
  intro x V
  refine ⟨(hdata x).1,(hdata x).2,(hband x).1,(hband x).2,?_⟩
  exact Time.uniform_dependence (Scales.T_pos b).le σ.pos σ.thin p.omega_eq
    (fun t => (p.time_eq t).le) (u := fun y => w+z y) (continuous_const.add hz.1) x

end GsqgSingular.FirstGraph
