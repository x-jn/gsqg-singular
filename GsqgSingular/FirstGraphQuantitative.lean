/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstGraphContinuity
public import GsqgSingular.FirstGraphStability

@[expose] public section

/-!
# Sensitivity of the selected graph and all its initial jets

The comparison uses the two exteriors at the same graph. In particular
it incurs only a polynomial loss even for a change between arbitrary
members of the trial class. There is no loss growing with the initial
derivative order in the power of the packet scale.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.FirstGraph.Scale
open Horizontal Horizontal.VerticalJet Propagator WeightedStep GraphLevel GraphLevel.ErrorMode
open Horizontal.Capped (Grid)

open Band (density)
open Carrier.Lift (TraceBounds)

variable (p : Scale) {G : Grid} {α ε ρ : ℝ} {φ : ℝ → ℝ} {M : ℕ}
    {X : Type*}

def variation (μ : ℝ) (w : p.Layer G ε M)
    (g : X → p.Layer G ε M → p.Layer G ε M) (z : X → p.Layer G ε M) (x y : X) :=
  min ‖g x (w+z y) - g y (w+z y)‖ (2 * μ)

def Stable (μ : ℝ) (J : ℕ → ℝ) (w : p.Layer G ε M)
    (g : X → p.Layer G ε M → p.Layer G ε M) (z : X → p.Layer G ε M) : Prop :=
  ∀ x y,
    let δ := p.L^159 * p.variation μ w g z x y
    ‖z x-z y‖ ≤ p.lowerCost M * δ ∧
    ∀ n, Estimates.Bounded (Estimates.domain ε) n ((2*(1+p.l))^n * (J n * δ))
      (p.initial (w+z x) - p.initial (w+z y))

theorem comparison_power {A B : ℝ} (hA : A ≤ p.L) (hB : B ≤ p.L^157)
    (ha : 0 ≤ A) (hb : 0 ≤ B) : 4/3 * A * B ≤ p.L^159 := by
  have hl := p.pos
  have h : (4:ℝ)/3 ≤ p.L := (by norm_num : (4:ℝ)/3 ≤ 2).trans p.large
  calc
    _ ≤ p.L * p.L * p.L^157 := by gcongr
    _ = _ := by ring

variable (W : StripProfile α ε φ) (σ : Band.Scales (α-1) ρ ε)
    [IsProbabilityMeasure (density φ)]
    {D : Family ε M} (R : D.TorusResponse p.W G.measure)
    {K μ b r d : ℝ} {F : p.Modes (domain ε) M}

theorem stable_selection
    (hM : (M:ℝ)+1 ≤ p.L) (hT : p.T ≤ p.L^41) (hK : 0 ≤ K)
    (hf : p.Estimates (energyMap W σ M) K F)
    (hd : ∀ k f g, F k (f-g) = F k f - F k g)
    (h₀ : ∀ k N, 7/2 < |k| → WeightedStep.extend (F k N) (-p.T) = 0)
    (hs : ∀ n k N, SmoothTrace W (firstTraceCost W σ n) n
      (WeightedStep.extend (F k N) (-p.T)))
    (htrace : p.r * p.L^5 ≤ 1)
    (hr : 8*r < 1) (hb : 0 ≤ b)
    (w e : p.Layer G ε M) (g : X → p.Layer G ε M → p.Layer G ε M)
    (hw : ‖w‖ + 2 * (p.lowerCost M * b) ≤ r)
    (ht : ∀ u, p.bill (energyMap W σ M) (p.tangent R w u) ≤ d * p.mass (energyMap W σ M) u)
    (hμ : 0 ≤ μ)
    (hgw : ∀ x u, ‖u‖ ≤ r → ‖g x u‖ ≤ μ)
    (hg : ∀ x u v, ‖u‖ ≤ r → ‖v‖ ≤ r → ‖g x u - g x v‖ ≤ μ * ‖u-v‖)
    (hstep : cost M K 1 * (d + p.remainderCost D (Real.sqrt 2) r b μ) ≤ 1/4)
    (hκ : cost M K 1 ≤ p.L)
    (hu : p.sourceCost M (Real.sqrt 2) ≤ p.L^157)
    {z : X → p.Layer G ε M} (hz : ∀ x, p.mass (energyMap W σ M) (z x) ≤ b)
    (he : ∀ x i, p.mode (z x) i =
      F (G.freq i) (p.mode (p.source R w e (g x) (z x)) i)) :
    p.Stable μ (tracePrice W σ) w g z := by
  let ι := energyMap W σ M
  have hc := Real.sqrt_nonneg 2
  have hι := dominated_energy W σ M
  intro x y δ
  have h := p.compare_selected R ι hc hι hM hT hK hf hd hr hb w e (g x) hw ht
    hμ (hg x) hstep (g y) (hz x) (hz y) (he x) (he y)
  have hwz := (p.inside hb hw (p.ordinary_le ι hc hι (hz y))).2
  have hmin : ‖g x (w+z y) - g y (w+z y)‖ ≤ p.variation μ w g z x y :=
    le_min le_rfl ((_root_.norm_sub_le _ _).trans
      ((add_le_add (hgw x _ hwz) (hgw y _ hwz)).trans_eq (two_mul _).symm))
  have hmain : p.mass ι (z x-z y) ≤ δ :=
    h.trans (mul_le_mul (p.comparison_power hκ hu (cost_nonneg _ _ _)
      (p.sourceCost_nonneg _ hc)) hmin (norm_nonneg _) (pow_nonneg p.pos.le _))
  refine ⟨p.ordinary_le ι hc hι hmain,?_⟩
  intro n
  let u := p.source R w e (g x) (z x) - p.source R w e (g y) (z y)
  have hm (i : ℤ) : p.mode (z x-z y) i = F (G.freq i) (p.mode u i) := by
    unfold u
    rw [p.mode_sub,p.mode_sub,hd,he,he]
  obtain ⟨j,hj,hS,hB⟩ := p.trace_response W σ h₀ hs hm htrace hmain n
  exact (hj.bound W.width W.thin p.freq hS hB).congr (p.initial_delta w (z x) (z y))

end GsqgSingular.FirstGraph.Scale
