/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelResponseSmooth
public import GsqgSingular.GraphLevelResponseSymmetry
public import GsqgSingular.GraphLevelResponseSolution
public import GsqgSingular.WaveClockInteraction

@[expose] public section

/-!
# From the coefficient equations to the scalar on the first strip
-/

noncomputable section
open Set MeasureTheory
open scoped Real
namespace GsqgSingular.GraphLevel.ErrorMode.Family.TorusResponse
open Horizontal Horizontal.Weights
open Horizontal.KernelData (Strip Hermitian)
open Time (J column shifted Trace Follows OddAt SmoothCoefficients scaledX)

variable {S ε l : ℝ} {m n N : ℕ} {hN : 0 < N}
    {V : Weights (J S)} {D : Family ε m} {φ : ℝ → ℝ}

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1050000

/-- All graph hypotheses, including joint smoothness, follow from the
Fourier data. Central symmetry need only be supplied at the initial time. -/
theorem smooth_solution (R : D.TorusResponse V (Mixed.first N hN)) (hn : n+1 ≤ m)
    (hS : 0 < S) (hφ : Band.Bump ε φ)
    (hq : D.q = fun y => (signedDensity φ y : ℂ))
    (hc : D.c = GraphKernel.greenConstant D.α) (hχ : D.χ = fun _ => 1)
    (hV : ∀ t, V.w t ≤ 1) (hω : ∀ t, V.ω t = l) (hgrid : l*D.L = 2*π*N)
    {u : Strip V (Mixed.first N hN) ε m}
    (hu : ‖u‖ ≤ 1/32) (hr : Hermitian u) (hs : SmoothCoefficients hS.le u)
    (heq : R.FrequencyEquation hS.le hn u) :
    let Z := column hS.le u 0
    let θ := torusPath D.period.pos (D.δ^D.α) D.δ (signedDensity φ) (fun _ => l) Z
    let v := fun t => Synthesis.velocity D.α (θ t)
    Solves D.α (θ 0) S θ v ∧
      Datum (GsqgSingular.center (θ 0)) ∧
      Solves D.α (GsqgSingular.center (θ 0)) S (fun t x => θ t x - mean (θ 0)) v ∧
      (∀ t ∈ J S, mean (θ t) = mean (θ 0)) ∧
      (∀ t ∈ J S, ∀ X, ∀ y ∈ bands ε,
        θ t (D.δ • (X,y + Z ((t,l*X),y))) = D.δ^D.α * Band.b φ y) ∧
      (OddAt u ⟨0,left_mem_Icc.mpr hS.le⟩ →
        ∀ t ∈ J S, Function.Even (θ t) ∧ v t 0 = 0) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := R.solution hn hφ hq hc hχ hS hV hω hgrid
    (hs.joint hS D.small D.upper hω) hu (Time.column_represents hS.le hr) heq
  exact ⟨h₁,h₂,h₃,h₄,h₅,fun ho => h₆ (ho.column_odd hS.le)⟩

/-- Adding the correction to its carrier gives transport of the first
scalar under the actual combined velocity. The equivalence isolates the
remaining matching condition for the exterior data. -/
theorem interaction (R : D.TorusResponse V (Mixed.first N hN))
    (hS : 0 < S) (hφ : Band.Bump ε φ)
    (hq : D.q = fun y => (signedDensity φ y : ℂ))
    (hc : D.c = GraphKernel.greenConstant D.α) (hχ : D.χ = fun _ => 1)
    (hV : ∀ t, V.w t ≤ 1) (hω : ∀ t, V.ω t = l) (hgrid : l*D.L = 2*π*N)
    {hn : n+1 ≤ m} {w z g e : Strip V (Mixed.first N hN) ε m}
    (hu : ‖w+z‖ ≤ 1/32) (hr : Hermitian (w+z)) (hs : SmoothCoefficients hS.le (w+z))
    {θ : Path} (hθ : UniformDecay.Regular S θ)
    (he : Trace hS.le (w+z) g (fun t => FirstScale.cellExterior D.α D.δ D.L (θ t)))
    (hw : Follows hS.le w (scaledX hn (R.plane.apply w - e)))
    (hz : Follows hS.le z (scaledX hn (R.plane.L z + R.source w z g e))) :
    let Z := shifted S (column hS.le (w+z) 0)
    let F := FirstScale.firstTorus D.period.pos S l (D.δ^D.α) D.δ (signedDensity φ) Z
    let G := F + θ
    let u := fun t => Synthesis.velocity D.α (G t)
    UniformDecay.Regular S F ∧
      (∀ t ∈ J S, ∀ x, HasDerivWithinAt (fun r => F r x)
        (-(fderiv ℝ (F t) x (u t x))) (J S) t) ∧
      (∀ t ∈ J S, ∀ X, ∀ y ∈ bands ε,
        F t (D.δ • (X,y + Z ((t-S,l*X),y))) = D.δ^D.α * Band.b φ y) ∧
      ((∀ X, TorusFlow.Trajectory S u X → ∀ t ∈ J S, θ t (X t) = θ 0 (X 0)) ↔
        Solves D.α (G 0) S G u ∧ Datum (GsqgSingular.center (G 0)) ∧
          Solves D.α (GsqgSingular.center (G 0)) S (fun t x => G t x - mean (G 0)) u) := by
  have hl : 0 < l := by
    rw [← hω ⟨0,left_mem_Icc.mpr hS.le⟩]
    exact V.ω_pos _
  obtain ⟨_,hsize,hper,_,heq⟩ := R.first_graph hS hφ hq hc hχ hV hω hgrid hu hr he hw hz
  exact FirstScale.first_interaction D.ha D.hb hφ D.small D.upper hS
    (hs.first hS D.small D.upper hω) hsize D.period.pos (by linarith [D.period.hl])
    D.period.hd D.period.hs hl hgrid hper hθ heq

end GsqgSingular.GraphLevel.ErrorMode.Family.TorusResponse
