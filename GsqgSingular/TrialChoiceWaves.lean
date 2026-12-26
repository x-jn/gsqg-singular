/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CarrierPrincipalMatch
public import GsqgSingular.LateGraphSolver

@[expose] public section

/-! # One frozen wave and a common pair of hyperplane selectors -/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.TrialChoice

open MeasureTheory Horizontal Horizontal.VerticalJet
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

/-- All coordinates are fixed before the path A, including the projections
used to select the inhomogeneous solutions. -/
structure Frozen [IsProbabilityMeasure (density φ)] (w : StripProfile α ε φ)
    (σ : Band.Scales (α-1) R ε) (p M m b c : ℕ) (E B ρ c₀ d C : ℝ)
    (H : ℕ → ℝ) (D : coefficientData) (C₂ C₁ CQ : ℕ → ℕ → ℝ) (L : ℝ) where
  l : ℝ
  x : Band.Space (density φ)
  y : Band.Space (density φ)
  z : ℝ
  f : ℝ → ℂ
  Z : Coeff
  u : Jet (domain ε) M
  proj : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)
  dir : ℝ → Graph (density φ)
  large : 1 ≤ L
  room : 2 * Real.exp R * 2^M ≤ scaleQ L
  pay : scaleQ L ^ waveDegree α M ⌈E⌉₊ ≤ Real.exp (c₀ * L)
  wave : WaveAt α ε R ρ B L R d φ w.bump p D C₂ C₁ CQ l f Z
  tuned : Tuned (density φ) (α-1) R (scaleMu L) l
  unit : ⟪Band.e (density φ),x⟫ = 1
  mode : Band.Mode (density φ) (α-1) l 0 (scaleMu L) x y
  sign : z < 0
  jet : ∀ j, JetBound ε f j (H j)
  freq : l ∈ Icc (FirstProfile.bottom α w.bump) (FirstProfile.threshold α w.bump)
  zero : value 0 u = Z 1 1
  size : ‖u‖ ≤ H M
  start : w.embed M u = graphMap σ w.bump.profile (z • growing x y)
  eigen : w.graphMatrix M (l,0) u = (l*scaleMu L) • u
  lower : Real.sqrt 2 * d ≤ ‖graphMap σ w.bump.profile (z • growing x y)‖
  upper : ‖graphMap σ w.bump.profile (z • growing x y)‖ ≤ Real.sqrt 2
  solvers : ∀ A : Motion L E, A.f = l → ∃ F, A.Solver w σ m b c C proj dir F
  principal : ∀ A : Motion L E, A.f = l → A.c₀ = c₀ →
    let g := graphMap σ w.bump.profile (z • growing x y)
    ∃ X : ℝ → FullGraph (density φ),
      A.schedule.GraphPrincipal σ w.bump.profile zero_le_one
        (principalProjection x y) (modeTerminal x y) g ((L^78)⁻¹) X ∧
      (∀ V, A.schedule.GraphPrincipal σ w.bump.profile zero_le_one
        (principalProjection x y) (modeTerminal x y) g ((L^78)⁻¹) V →
          EqOn V X (Icc A.s 0)) ∧ Carrier.Principal.Lifted w A u X

/-- The two jet weights and the degree p can depend on the desired accuracy.
The positive lower bound and the table H precede them all. -/
theorem frozen (w : StripProfile α ε φ) (σ : Band.Scales (α-1) R ε) :
    have _hprob := w.bump.probability
    ∃ d > 0, ∃ H : ℕ → ℝ,
    ∀ (M m b c : ℕ) {p : ℕ} {B ρ : ℝ}, 1 ≤ p → 1 ≤ B → 0 ≤ ρ →
    ∀ (E : ℝ) {c₀ : ℝ}, c₀ ∈ Ioc (0:ℝ) 1 →
      30*⌈E⌉₊+200 ≤ b → WeightedStep.movingFloor α E m b ≤ c →
    ∃ (D : coefficientData) (C₂ C₁ CQ : ℕ → ℕ → ℝ) (C : ℝ),
      (∀ a, ∀ z ∈ pairs p, 0 ≤ D a z) ∧ 0 < C ∧
      ∀ᶠ L : ℝ in atTop, Nonempty (Frozen w σ p M m b c E B ρ c₀ d C H D C₂ C₁ CQ L) := by
  have hprob := w.bump.probability
  obtain ⟨d,hd,H,hW⟩ := Carrier.Principal.selected w σ
  refine ⟨d,hd,H,?_⟩
  intro M m b c p B ρ hp hB hρ E c₀ hc₀ hb hc
  obtain ⟨D,C₂,C₁,CQ,hD,hL⟩ := hW M hp hB hρ E hc₀
  obtain ⟨C,hC,hS⟩ := Motion.solver_eventually w σ m b c E hb hc
  refine ⟨D,C₂,C₁,CQ,C,hD,hC,?_⟩
  filter_upwards [hL,hS] with L hs hsolve
  obtain ⟨h₁,h₂,h₃,l,x,y,z,f,Z,u,hw,ht,hx,hm,hz,hj,hf,hv,hb',he,hg,hlo,hhi,ha⟩ := hs
  obtain ⟨U,Y,hY⟩ := hsolve ht
  exact ⟨⟨l,x,y,z,f,Z,u,U,Y,h₁,h₂,h₃,hw,ht,hx,hm,hz,hj,hf,hv,hb',he,hg,hlo,hhi,hY,ha⟩⟩

end GsqgSingular.TrialChoice
