/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandDensity
public import GsqgSingular.Horizontal.Total

@[expose] public section

/-!
# The normalized smooth growing displacement and its vertical jets

The external sign in the first strip is kept separate. The growing
wave itself has positive real part on the positive strip.
-/

noncomputable section
open Set MeasureTheory
open scoped ComplexConjugate ContDiff
namespace GsqgSingular.Band
open Horizontal Horizontal.VerticalJet

structure SmoothWave (ε : ℝ) (φ : ℝ → ℝ) (q k μ : ℝ) (f : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ f
  mode : GraphMode (density φ) q k 0 μ f
  upper : ∀ z ∈ domain ε, ‖f z‖ ≤ 1
  attains : ∃ z ∈ domain ε, ‖f z‖ = 1
  symmetry : ∀ z ∈ domain ε, f (-z) = -conj (f z)
  positive : ∀ z ∈ I ε, 0 < (f z).re

/-- A lift with the actual sum of vertical derivative suprema. -/
def JetBound (ε : ℝ) (f : ℝ → ℂ) (m : ℕ) (C : ℝ) : Prop :=
  ∃ v : Jet (domain ε) m, ‖v‖ ≤ C ∧ EqOn (value 0 v) f (domain ε)

end GsqgSingular.Band
