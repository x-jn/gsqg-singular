module

public import GsqgSingular.HyperplaneReality

@[expose] public section

/-!
# The negative coefficient selected by the positive one

With conjugate input, the conjugate solution has the minimum-norm
property at the same terminal time, with the conjugate normal.
The same two-window constants therefore work for both signs.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open Set MeasureTheory Filter
open Band (Scales Profile)

variable {ν : Measure ℝ} {q R ε a e t δ L μ l k η r₀ : ℝ}

theorem FullBounds.conjugate {V D I J : ℝ} {ρ : ℝ → ℝ} {X : ℝ → FullGraph ν}
    (h : FullBounds a e t V D I J ρ X) :
    FullBounds a e t V D I J ρ (fun r => graphConj ν (X r)) := by
  constructor
  · intro r hr
    simp only [graphConj_norm]
    exact h.early r hr
  intro r hr
  simp only [graphConj_norm]
  exact h.late r hr

variable [IsProbabilityMeasure ν]
variable {w : Schedule a t δ} {P : Graph ν →L[ℝ] Graph ν} {Y : Graph ν}
variable {N : ℝ → FullGraph ν}

namespace Window

variable (v : Window ν q R L μ l k η r₀ e w P Y) (s : Scales q R ε) (p : Profile ε ν)
variable (hN : IntervalIntegrable N volume a t)

def negativePath (r : ℝ) := graphConj ν (v.fullPath s p hN r)

theorem negativePath_solves :
    w.GraphSolution q (-k) (fun r => graphConj ν (N r)) a
      (v.negativePath s p hN a) (v.negativePath s p hN) :=
  (v.fullPath_solves s p hN).conjugate s p

theorem negativePath_terminal :
    graphBracket s p (graphConj ν (graphMap s p Y)) (v.negativePath s p hN v.ending) = 0 := by
  rw [negativePath,graphConj_bracket,v.fullPath_terminal,map_zero]

theorem negativePath_minimum {g : ℝ → FullGraph ν}
    (hg : w.GraphSolution q (-k) (fun r => graphConj ν (N r)) a (g a) g)
    (ht : graphBracket s p (graphConj ν (graphMap s p Y)) (g v.ending) = 0) :
    ‖v.negativePath s p hN a‖ ≤ ‖g a‖ ∧
      (‖g a‖ ≤ ‖v.negativePath s p hN a‖ → EqOn g (v.negativePath s p hN) (Icc a t)) := by
  have h := hg.conjugate s p
  rw [neg_neg,show (fun r => graphConj ν (graphConj ν (N r))) = N from
    funext (fun r => graphConj_sq _)] at h
  have hb := graphConj_bracket s p (graphConj ν (graphMap s p Y)) (g v.ending)
  rw [graphConj_sq,ht,map_zero] at hb
  have hmin := v.fullPath_minimum s p hN (g := fun r => graphConj ν (g r)) h hb
  simp only [graphConj_norm] at hmin
  rw [negativePath,graphConj_norm]
  refine ⟨hmin.1,?_⟩
  intro hga r hr
  have he : graphConj ν (g r) = v.fullPath s p hN r := hmin.2 hga hr
  rw [negativePath,← he,graphConj_sq]

end Window
end GsqgSingular.Hyperplane
