/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstGraphTrace
public import GsqgSingular.FirstGraphSource
public import GsqgSingular.PropagatorCompatibility
public import GsqgSingular.GraphLevelResponseInitial

@[expose] public section

/-!
# Recovering every initial derivative of the selected path

Equality in the Hilbert embedding determines the two continuous
representatives on the closed bands, including their endpoints.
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

variable (p : Scale) {G : Grid} {ε α : ℝ} {φ : ℝ → ℝ} {M : ℕ}
    (W : StripProfile α ε φ)
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ι : Jet (domain ε) M →L[ℝ] H)
    {C B : ℝ}

theorem traceCost_le (hr : p.r * p.L^5 ≤ 1) (n : ℕ) (hB : 0 ≤ B) :
    p.traceCost n B ≤ (9/2)^n * B := by
  rw [traceCost,← mul_assoc,mul_assoc _ p.r]
  exact mul_le_of_le_one_right (by positivity) hr

theorem first_traceCost (α : ℝ) {L l : ℝ} (hL : 2 ≤ L) (hl : 0 < l) :
    (first α hL hl).r * (first α hL hl).L^5 ≤ 1 := by
  have h : 1 ≤ L := by linarith
  have h' := zero_lt_one.trans_le h
  change 1/L^78 * L^5 ≤ 1
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),one_mul]
  exact pow_le_pow_right₀ h (by decide)

theorem smooth_initial (hc : 0 ≤ C) (hι : Dominated ι C)
    (hτ : ∀ x, Real.sqrt 2 * ‖ι x‖ = ‖W.embed M x‖)
    (hr : p.r * p.L^5 ≤ 1)
    {b : ℝ} {u : p.Layer G ε M} (hm : p.mass ι u ≤ b)
    (hz : ∀ i, 7/2 < |G.freq i| → p.mode u i p.start = 0)
    (n : ℕ) (hB : 0 ≤ B)
    (hg : ∀ i, ∃ x : Jet (domain ε) n, W.embed n x = W.embed M (p.mode u i p.start) ∧
      ‖x‖ ≤ B * ‖W.embed M (p.mode u i p.start)‖) :
    ∃ g, Time.InitialJet (N := G.N) (hN := G.positive) p.duration.le u n g ∧
      Summable (Time.startWeight G.N n g) ∧
      ∑' i, Time.startWeight G.N n g i ≤ ((9/2)^n * B) * b := by
  choose g he hb using hg
  have hx (i : ℤ) : ‖g i‖ ≤ B * (Real.sqrt 2 * ‖ι (p.mode u i p.start)‖) := by
    rw [hτ]
    exact hb i
  obtain ⟨hs,hh⟩ := p.initial_sum ι hc hι n hB hz hx
  refine ⟨g,?_,hs,hh.trans (mul_le_mul (p.traceCost_le hr n hB) hm
    (p.mass_nonneg ι u) (by positivity))⟩
  intro i y
  have h := congrFun (W.embed_value_eq (he i).symm) y
  rw [p.mode_start] at h
  exact h

end GsqgSingular.FirstGraph.Scale
