/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstGraphInitial
public import GsqgSingular.FirstGraphCorrector
public import GsqgSingular.WeightedStepFirst
public import GsqgSingular.GraphLevelResponseAtoms
public import GsqgSingular.CarrierStripTraces

@[expose] public section

/-!
# From selected coefficient equations to the graph equation

The initial estimates are uniform over every source on the first
lattice. A shifted clock turns the same equations into Follows on
the entire closed interval.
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

variable (p : Scale) {G : Grid} {α ε ρ : ℝ} {φ : ℝ → ℝ} {M n : ℕ}
    {D : Family ε M} (R : D.TorusResponse p.W G.measure)

section
variable (W : StripProfile α ε φ) (σ : Band.Scales (α-1) ρ ε)

theorem dominated_energy (M : ℕ) :
    Dominated (energyMap W σ M) (Real.sqrt 2) := fun x =>
  mul_le_mul_of_nonneg_left (energyMap_bound W σ x) (Real.sqrt_nonneg _)

theorem exact_energy (x : Jet (domain ε) M) :
    GraphKernel.tau (signedProfile φ) (value 0 x) =
      Real.sqrt 2 * ‖energyMap W σ M x‖ := by
  rw [sqrt_energyMap,W.embed_norm]

variable [IsProbabilityMeasure (density φ)]

def tracePrice (n : ℕ) := (9/2)^n * firstTraceCost W σ n

theorem tracePrice_nonneg (n : ℕ) : 0 ≤ tracePrice W σ n :=
  mul_nonneg (by positivity) (zero_le_one.trans (firstTraceCost_one W σ n))

theorem trace_response {F : p.Modes (domain ε) M} {z u : p.Layer G ε M}
    (h₀ : ∀ k N, 7/2 < |k| → WeightedStep.extend (F k N) (-p.T) = 0)
    (hs : ∀ n k N, SmoothTrace W (firstTraceCost W σ n) n
      (WeightedStep.extend (F k N) (-p.T)))
    (hf : ∀ i, p.mode z i = F (G.freq i) (p.mode u i))
    (hr : p.r * p.L^5 ≤ 1) {b : ℝ}
    (hm : p.mass (energyMap W σ M) z ≤ b) :
    TraceBounds (N := G.N) (hN := G.positive) p.duration.le z (tracePrice W σ) b := by
  have hh (i : ℤ) : p.mode z i p.start =
      WeightedStep.extend (F (G.freq i) (p.mode u i)) (-p.T) := by
    rw [hf,WeightedStep.extend_on _ (show -p.T ∈ p.I from p.start.property)]
    rfl
  intro n
  exact p.smooth_initial W (energyMap W σ M) (Real.sqrt_nonneg _)
    (dominated_energy W σ M) (sqrt_energyMap W σ) hr hm
    (fun i hi => (hh i).trans (h₀ _ _ hi)) n (zero_le_one.trans (firstTraceCost_one W σ n))
    (fun i => by rw [hh]; exact hs _ _ _)

end

theorem follows_response (W : StripProfile D.α ε φ)
    (hq : D.q = signedProfile φ)
    (hc : D.c = GraphKernel.greenConstant D.α)
    (hχ : D.χ = fun _ => 1)
    {F : p.Modes (domain ε) M} {z u : p.Layer G ε M}
    (hs : ∀ k N, IsResponse W
      (Schedule.frozen (-p.T) 0 p.l 0 p.freq.le le_rfl) k N (F k N))
    (hf : ∀ i, p.mode z i = F (G.freq i) (p.mode u i))
    (hn : n+1 ≤ M) :
    Time.Follows p.duration.le z (Time.scaledX hn (R.plane.L z + u)) := by
  refine Family.TorusResponse.follows_of_atoms (N := G.N) (hN := G.positive)
    R W p.duration p.freq p.omega_eq hq hc hχ hn (zᵢ := p.mode z) (Fᵢ := p.mode u)
    (fun _ _ => rfl) (fun _ _ => rfl) ?_
  intro i
  rw [hf]
  exact hs _ _

end GsqgSingular.FirstGraph.Scale
