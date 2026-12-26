/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelResponseTime
public import GsqgSingular.GraphLevelPartial

@[expose] public section

/-!
# Transfer from the lifted lattice equation to the periodic gSQG solution
-/

noncomputable section
open Set MeasureTheory
open scoped ContDiff Real

namespace GsqgSingular.GraphLevel.ErrorMode.Family.TorusResponse
open Horizontal Horizontal.VerticalJet Horizontal.Weights Horizontal.StarProduct
open Horizontal.KernelData (Strip)

variable {m n N : ℕ} {ε S l : ℝ} {φ : ℝ → ℝ} {Z : Event → ℝ}
    {W : Weights (Icc (0 : ℝ) S)} {D : Family ε m} {hN : 0 < N}

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1200000

/-- A smooth graph solving the lifted equation on the grid ℤ/N has a
physical realization. The two smallness bounds and the period are
consequences of the single norm bound and the Fourier representation. -/
theorem solution (R : D.TorusResponse W (Mixed.first N hN)) (hn : n+1 ≤ m)
    (hφ : Band.Bump ε φ) (hq : D.q = fun y => (signedDensity φ y : ℂ))
    (hc : D.c = GraphKernel.greenConstant D.α) (hχ : D.χ = fun _ => 1)
    (hS : 0 < S) (hw : ∀ t, W.w t ≤ 1) (hω : ∀ t, W.ω t = l)
    (hgrid : l*D.L = 2*π*N)
    (hz : ContDiffOn ℝ ∞ Z (shape (Icc 0 S) (bands ε)))
    {u : Strip W (Mixed.first N hN) ε m} (hu : ‖u‖ ≤ 1/32)
    (hrep : ∀ t, GraphKernel.Represents (Mixed.first N hN)
      (atTime u t) (GraphLevel.slice Z t))
    (heq : R.FrequencyEquation hS.le hn u) :
    let θ := torusPath D.period.pos (D.δ^D.α) D.δ (signedDensity φ) (fun _ => l) Z
    let v := fun t => Synthesis.velocity D.α (θ t)
    Solves D.α (θ 0) S θ v ∧
      Datum (GsqgSingular.center (θ 0)) ∧
      Solves D.α (GsqgSingular.center (θ 0)) S (fun t x => θ t x - mean (θ 0)) v ∧
      (∀ t ∈ Icc 0 S, mean (θ t) = mean (θ 0)) ∧
      (∀ t ∈ Icc 0 S, ∀ X, ∀ y ∈ bands ε,
        θ t (D.δ • (X,y + Z ((t,l*X),y))) = D.δ^D.α * Band.b φ y) ∧
      ((∀ x, ∀ y ∈ bands ε, Z ((0,-x),-y) = -Z ((0,x),y)) →
        ∀ t ∈ Icc 0 S, Function.Even (θ t) ∧ v t 0 = 0) := by
  have hsmall := graph_small D.small D.upper D.order (hz.of_le (by simp)) hw hu hrep
  have hl : l ≠ 0 := by
    let t₀ : Icc (0:ℝ) S := ⟨0,left_mem_Icc.mpr hS.le⟩
    rw [← hω t₀]
    exact (W.ω_pos t₀).ne'
  refine periodic_solution D.ha D.hb hφ D.small D.upper hS hz hsmall D.period.pos
    (by linarith [D.period.hl]) D.period.hd D.period.hs hl ?_ ?_
  · exact fun t ht => periodic_of_first hN hgrid (hrep ⟨t,ht⟩)
  · intro t ht
    let r : Icc (0:ℝ) S := ⟨t,ht⟩
    exact (R.graph_equation hn hφ hq hc hχ ht hz.continuousOn (hw r) hu
      (hrep r) (lam := fun _ => l) (hω r).symm).mpr (R.evolution_of_frequency hrep heq r)

end GsqgSingular.GraphLevel.ErrorMode.Family.TorusResponse
