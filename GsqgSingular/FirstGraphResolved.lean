/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstGraphQuantitative
public import GsqgSingular.FirstGraphSpectrum

@[expose] public section

/-!
# Solution on the entire lattice at a fixed scale

The input for the linear problem is selected before applying the
nonlinear contraction. This yields a continuous function of the
exterior trial, and estimates of every order at the left endpoint.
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

open Hyperplane (Schedule)
open Band (density)
open Carrier.Lift (TraceBounds)
open Horizontal.KernelData (Hermitian)

variable (p : Scale) {G : Grid} {ε ρ : ℝ} {φ : ℝ → ℝ} {M n : ℕ}
    {D : Family ε M} (R : D.TorusResponse p.W G.measure)
    (W : StripProfile D.α ε φ) (σ : Band.Scales (D.α-1) ρ ε)
    [IsProbabilityMeasure (density φ)]
    {X : Type*} [TopologicalSpace X] {K b μ Y : ℝ}

set_option maxHeartbeats 2700000 in
theorem lattice_result
    (hq : D.q = signedProfile φ) (hc : D.c = GraphKernel.greenConstant D.α)
    (hχ : D.χ = fun _ => 1)
    (hn : n+1 ≤ M) (hM : (M:ℝ) + 1 ≤ p.L) (hT : p.T ≤ p.L^41)
    (hr : p.r * p.L^5 ≤ 1)
    (hK : 0 ≤ K) {F : p.Modes (domain ε) M} (hF : p.Estimates (energyMap W σ M) K F)
    (heq : ∀ k N, IsResponse W
      (Schedule.frozen (-p.T) 0 p.l 0 p.freq.le le_rfl) k N (F k N))
    (hd : ∀ k f g, F k (f-g) = F k f - F k g)
    (hbar : ∀ k g, F (-k) (barPath g) = barPath (F k g))
    (ho : ∀ k N, EvenPotential N → OddCoefficient (F k N))
    (hf₀ : ∀ g, F 0 g = 0)
    (h₀ : ∀ k N, 7/2 < |k| → WeightedStep.extend (F k N) (-p.T) = 0)
    (hst : ∀ n k N, SmoothTrace W (firstTraceCost W σ n) n
      (WeightedStep.extend (F k N) (-p.T)))
    (w e : p.Layer G ε M) (g : X → p.Layer G ε M → p.Layer G ε M)
    {v a : p.Layer G ε (2*M+1)} {w₁ : p.Layer G ε M}
    (ha : p.Harmonic a) (h₁ : p.higher w₁ a) (hv : p.higher w v)
    (hw : ‖w‖ ≤ 1/64) (hvh : 8 * p.highNorm v ≤ 1/2)
    (how : w ∈ p.symmetric (-1) G ε M) (hee : e ∈ p.symmetric 1 G ε M)
    (he : ‖e‖ ≤ b^2)
    (hμ : 0 ≤ μ) (hμ' : μ ≤ b^2)
    (hgw : ∀ x u, ‖u‖ ≤ 1/32 → ‖g x u‖ ≤ μ)
    (hg : ∀ x u v, ‖u‖ ≤ 1/32 → ‖v‖ ≤ 1/32 → ‖g x u - g x v‖ ≤ μ * ‖u-v‖)
    (heg : ∀ x u, ‖u‖ ≤ 1/32 → u ∈ p.symmetric (-1) G ε M → g x u ∈ p.symmetric 1 G ε M)
    (hcg : ∀ u, ‖u‖ ≤ 1/32 → Continuous fun x => g x u)
    (hY : 1 ≤ Y) (hb : 0 ≤ b) (hs : p.L^159 * Y^2 * b ≤ 1/128)
    (hκ : cost M K 1 ≤ p.L)
    (hl : p.lowerCost M ≤ Y) (hu : p.sourceCost M (Real.sqrt 2) ≤ p.L^157)
    (hQ : expansionCost D (1/32) ≤ p.L) (hP : periodicCost D (1/32) ≤ b^2)
    (ht : cost M K 1 * p.slope D v a ≤ 1/8) :
    ∃ z : X → p.Layer G ε M, Continuous z ∧
      (∀ x, ‖z x‖ ≤ p.lowerCost M * b) ∧ (∀ x, Hermitian (z x)) ∧
      (∀ x t, Time.OddAt (z x) t) ∧
      (∀ x, TraceBounds (N := G.N) (hN := G.positive) p.duration.le
        (z x) (tracePrice W σ) b) ∧
      p.InitialDependence w z ∧ p.Stable μ (tracePrice W σ) w g z ∧
      (∀ x, p.Narrow (z x)) ∧
      ∀ x, Time.Follows p.duration.le (z x) (Time.scaledX hn
        (R.plane.L (z x) + R.source w (z x) (g x (w + z x)) e)) := by
  let ι := energyMap W σ M
  have hι : Dominated ι (Real.sqrt 2) := dominated_energy W σ M
  have hτ (x) : GraphKernel.tau D.q (value 0 x) = Real.sqrt 2 * ‖ι x‖ := by
    rw [hq]; exact exact_energy W σ x
  have hc' := Real.sqrt_nonneg 2
  have h₁₆ : ‖w‖ ≤ 1/32 := hw.trans (by norm_num)
  have hcarrier : ∀ z, p.bill ι (p.tangent R w z) ≤ p.slope D v a * p.mass ι z :=
    p.tangent_bill R ι hc' hι hτ D.small D.upper hv ha h₁ (by linarith only [hw]) hvh
  have hball := reserve_ball p.one_le hY hb hs hw hl
  have hstep := p.small_step hY hb hs hc' (cost_nonneg _ _ _) hκ hl hu hQ hP hμ' ht
  have hinit (x : X) :=
    reserve_error p.one_le hY hb hs hκ hu (cost_nonneg _ _ _) (p.sourceCost_nonneg M hc')
      (hw.trans (by norm_num : (1:ℝ)/64 ≤ 1)) (norm_nonneg w)
      ((hgw x w h₁₆).trans hμ') hP he
  obtain ⟨z,hz,hout⟩ := p.corrector R ι hc' hι hM hT hK hF hd hbar ho hf₀
    (q := signedDensity φ) hq (signedDensity_odd _) (by rw [hχ]; exact fun _ => rfl)
    (by norm_num : (8:ℝ) * (1/32) < 1) hb w e g hball how hee hcarrier
    hμ hg heg hcg hinit hstep
  refine ⟨z,hz,fun x => (hout x).2.1,fun x => ?_,fun x => ?_,fun x => ?_,?_,?_,fun x => ?_,fun x => ?_⟩
  · exact (p.odd_iff.mp (hout x).2.2.1).1
  · exact (p.odd_iff.mp (hout x).2.2.1).2
  · exact p.trace_response W σ h₀ hst (hout x).2.2.2.2 hr (hout x).1
  · exact fun m x _ hδ => p.initial_continuous W σ hd h₀ hst hr w hz
      (u := fun y => p.source R w e (g y) (z y)) (fun y => (hout y).2.2.2.2) m x hδ
  · exact p.stable_selection W σ R hM hT hK hF hd h₀ hst hr
      (by norm_num : (8:ℝ) * (1/32) < 1) hb w e g hball hcarrier hμ hgw hg hstep
      hκ hu (fun x => (hout x).1) (fun x => (hout x).2.2.2.2)
  · exact p.narrow_response hf₀ h₀ (hout x).2.2.2.2
  · exact p.follows_response R W hq hc hχ heq (hout x).2.2.2.2 hn

end GsqgSingular.FirstGraph.Scale
