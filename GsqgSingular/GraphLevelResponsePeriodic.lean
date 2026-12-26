/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelResponseC1
public import GsqgSingular.GraphLevelResponseSolution

@[expose] public section

/-!
# Closed periodic profile from the frequency equation
-/

noncomputable section
open Set MeasureTheory
open scoped ContDiff Real
namespace GsqgSingular.GraphLevel.ErrorMode.Family.TorusResponse
open Horizontal Horizontal.Weights
open Horizontal.KernelData (Strip Hermitian)
open Time (column J)

variable {S ε l : ℝ} {m n N : ℕ} {hN : 0 < N}
    {W : Weights (J S)} {D : Family ε m} {φ : ℝ → ℝ}

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1100000

/-- Exact C¹ solution on the scaled cell from a small Hermitian Fourier
trajectory. No independent graph or time differentiability hypothesis
is used. -/
theorem periodic_profile (R : D.TorusResponse W (Mixed.first N hN))
    (hn : n+1 ≤ m) (hφ : Band.Bump ε φ)
    (hq : D.q = fun y => (signedDensity φ y : ℂ))
    (hc : D.c = GraphKernel.greenConstant D.α) (hχ : D.χ = fun _ => 1)
    (hS : 0 < S) (hw : ∀ t, W.w t ≤ 1) (hω : ∀ t, W.ω t = l)
    (hgrid : l*D.L = 2*π*N)
    {u : Strip W (Mixed.first N hN) ε m} (hu : ‖u‖ ≤ 1/32) (hr : Hermitian u)
    (heq : R.FrequencyEquation hS.le hn u) :
    let Z := column hS.le u 0
    let w : Path := fun t =>
      periodize D.period.pos (scalarPath (signedDensity φ) (fun _ => l) Z t)
    let K := periodicKernel D.α D.δ
    ContDiffOn ℝ 1 (Function.uncurry w) (J S ×ˢ (univ : Set Point)) ∧
      ∀ t ∈ J S,
        (∀ Y, Function.Periodic (fun X => w t (X,Y)) D.L) ∧
        (∀ X, Function.Periodic (fun Y => w t (X,Y)) D.L) ∧
        (∀ z, w t z ∈ Icc (0:ℝ) 1) ∧
        (∀ X, ∀ y ∈ bands ε, w t (X,y + Z ((t,l*X),y)) = Band.b φ y) ∧
        (∀ z, HasDerivWithinAt (fun r => w r z)
          (-(fderiv ℝ (w t) z (hamiltonian (fderiv ℝ (cellPotential D.L K (w t)) z)))) (J S) t) := by
  intro Z w K
  obtain ⟨A,hrep,he⟩ := R.admissible_graph hS hφ hq hc hχ hw
    (lam := fun _ => l) (fun t => (hω t).symm) hu hr heq
  have hi := uniqueDiffOn_Icc hS
  have hp := normalized hφ D.upper
  have hL : 5/2 < D.L := by linarith [D.period.hl]
  have hl : l ≠ 0 := by
    rw [← hω ⟨0,left_mem_Icc.mpr hS.le⟩]
    exact (W.ω_pos _).ne'
  have h0 (t : ℝ) (ht : t ∈ J S) (z : Point) :
      5/4 ≤ |z.2| → scalarPath (signedDensity φ) (fun _ => l) Z t z = 0 :=
    (A.W_bounds ht z.1 z.2 hp.upper hp.mass).2.2
  have hscale : ContDiffOn ℝ 1 (fun _ : ℝ => l) (J S) := contDiffOn_const
  refine ⟨periodize_joint D.period.pos hL h0 (A.path_C1 hi hscale),?_⟩
  intro t ht
  have hper : ∀ y ∈ bands ε, Function.Periodic (fun x => Z ((t,x),y)) (l*D.L) :=
    periodic_of_first hN hgrid (hrep ⟨t,ht⟩)
  refine ⟨A.periodize_horizontal (lam := fun _ => l) D.period.pos hper,
    periodize_vertical D.period.pos _,?_,?_,?_⟩
  · exact fun z => (A.W_bounds ht z.1 (center D.period.pos z.2) hp.upper hp.mass).1
  · intro X y hy
    have hz : |y + Z ((t,l*X),y)| < D.L - 5/4 :=
      (A.height_bound hi ht hy (l*X)).2.trans (by linarith)
    unfold w
    rw [periodize_chart D.period.pos hL (h0 t ht) hz]
    exact W_eq_b (lam := fun _ => l) hφ A hi ht hy X
  · intro z
    have hG := torus_kernel D.ha D.hb
    have hK := hG.scaled_strip D.L (D.δ^D.α) D.period.hd
    obtain ⟨M,hm,hM⟩ := A.periodic_horizontal_bound hi ht
      (mul_ne_zero hl D.period.pos.ne') hper
    have h := A.period_transport hi hscale hp hK D.period.pos hL
      (hG.scaled_vertical (D.δ^D.α) D.period.hs) ht hl (hasDerivWithinAt_const _ _ _)
      hm hM (he t ht) z
    simpa only [one_smul] using! h

end GsqgSingular.GraphLevel.ErrorMode.Family.TorusResponse
