/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphSelection
public import GsqgSingular.GraphLevelResponseSpatial
public import GsqgSingular.GraphLevelComparison

@[expose] public section

/-!
# The slow scalar profile across the entire physical plane

The analytic reserve pays for all mixed spatial derivatives at the moving
scale. Compare the graph to its own initial slice. The level comparison
theorem then includes the gaps and the two outer components.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 950000
open Set MeasureTheory
open scoped ENNReal ContDiff
namespace GsqgSingular.SlowGraph.Clock
open Causal Horizontal Horizontal.Capped Horizontal.VerticalJet
open GraphLevel

variable {T ε r R b : ℝ} {C : Clock T} {G : Grid} {m n : ℕ}
    {κ : ℝ → ℝ → ℝ} {φ lam : ℝ → ℝ} {Ψ : Causal.Time T → Field} {β ν : Scalar T}
    {u : C.Paths G (domain ε) m}

theorem free_bound (h : C.Reserve 0 m) (k : ℝ)
    (v : C(Causal.Time T, Jet (domain ε) m)) :
    (removeRadius C.physical).envelope k v ≤ weight C.weights ∞ k v := by
  refine (removeRadius C.physical).envelope_le _ _ (weight_nonneg _ _ _ _) fun t => ?_
  have ht := C.moment_le h k v t
  simp only [zero_mul,Real.exp_zero,one_mul] at ht
  change Real.exp (0*|k|)/1 * A (C.scale t) k (v t) ≤ _
  simpa only [zero_mul,Real.exp_zero,div_one,one_mul] using
    (A_le (C.pos t).le k (v t)).trans ht

theorem rescaled (he : 0 < ε) (he' : ε ≤ 1/10) (h : C.Reserve 0 m)
    (u : C.Paths G (domain ε) m) (t : Causal.Time T) :
    Estimates.Bounded (Estimates.domain ε) m (2^m*‖u‖)
      (Estimates.rescale (graphPath u) t (C.scale t)) := by
  let V := toFirst G (free_bound (ε := ε) h) u
  have hV : ‖V‖ ≤ ‖u‖ := extension_norm (free_bound h) u
  have hv := GraphLevel.ErrorMode.Time.rescaled_bound C.time.le he he' V t
  have hw : (removeRadius C.physical).w t = 1 := rfl
  rw [hw,mul_one] at hv
  refine (hv.enlarge (mul_le_mul_of_nonneg_left hV (by positivity))).congr ?_
  intro z _
  change (value 0 (synth G ∞ C.weights (domain ε) m (C.scale t*z.1) (C.clip t) u) z.2).re =
    (value 0 (StarProduct.synth G.measure (Weights.coeff V)
      (C.scale t*z.1) (C.clip t)) z.2).re
  rw [show V = toFirst G (free_bound (ε := ε) h) u from rfl,synth_first]

theorem frozen (hφ : Band.Bump ε φ) (he : ε ≤ 1/10) (lam : ℝ → ℝ)
    {Z : Event → ℝ} (h₀ : ∀ x y, Z ((0,x),y) = 0) :
    scalarPath (signedDensity φ) lam Z 0 = fun z => Band.b φ z.2 := by
  funext z
  change W (signedDensity φ) lam Z ((0,z.1),z.2) = Band.b φ z.2
  rw [W_eq_profile, ← tail_signedDensity hφ he,tail, ← integral_indicator measurableSet_Ioi]
  simp only [GraphLevel.profile,h₀,add_zero]
  rfl

theorem profile_estimate (hφ : Band.Bump ε φ) (he : 0 < ε) (he' : ε ≤ 1/10)
    (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {T r R b : ℝ} {C : Clock T} {G : Grid} {m : ℕ}
      {κ : ℝ → ℝ → ℝ} {lam : ℝ → ℝ} {Ψ : Causal.Time T → Field} {β ν : Scalar T}
      {u : C.Paths G (domain ε) m},
      n+1 ≤ m → Conclusion κ φ lam ν β Ψ r R b u →
      (∀ t : Causal.Time T, lam t = C.scale t) → C.Reserve 0 m → 2^m*r ≤ 1 →
      ∀ t : Causal.Time T,
      let v := scalarPath (signedDensity φ) lam (graphPath u) t - fun z => Band.b φ z.2
      ContDiff ℝ n v ∧ ∀ k ≤ n, ∀ z, ‖iteratedFDeriv ℝ k v z‖ ≤ K*(2^m*r) := by
  obtain ⟨K,hK,h⟩ := profile_difference hφ he he' n zero_le_one
  refine ⟨K,hK,?_⟩
  intro T r R b C G m κ lam Ψ β ν u hn hu hlam hR hr t
  have hnr := (norm_nonneg u).trans hu.small
  have hbound (s : Causal.Time T) :
      Estimates.Bounded (Estimates.domain ε) m (2^m*r)
        (Estimates.rescale (graphPath u) s (lam s)) := by
    rw [hlam]
    exact (rescaled he he' hR u s).enlarge
      (mul_le_mul_of_nonneg_left hu.small (by positivity))
  have hzero : Estimates.rescale (graphPath u) 0 (lam 0) = 0 :=
    funext fun z => hu.initial _ _
  have hdiff : Estimates.Bounded (Estimates.domain ε) n (2^m*r)
      (Estimates.rescale (graphPath u) t (lam t) -
        Estimates.rescale (graphPath u) 0 (lam 0)) := by
    rw [hzero,sub_zero]
    exact (hbound t).truncate (by omega)

  have hx := h _ _ _ _ lam lam t 0 hu.admissible t.property hu.admissible
    (left_mem_Icc.mpr C.time.le) (((hbound t).truncate hn).enlarge hr)
      (((hbound C.start).truncate hn).enlarge hr) (2^m*r) (by positivity) hdiff
  rw [frozen hφ he' lam hu.initial] at hx
  exact hx

end GsqgSingular.SlowGraph.Clock
