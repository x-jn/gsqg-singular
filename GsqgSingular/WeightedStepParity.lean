/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepSeed

@[expose] public section

/-!
# The parity subspace of the full complex graph

A real graph which is odd under simultaneous reflection has only the
first quadrature. The constraint at either end is imposed on each
quadrature separately. This proves the parity of the selected solution
without interchanging the kernel and an unbounded derivative.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set MeasureTheory Propagator Hyperplane
open Band (Profile Scales parity)
open scoped ComplexConjugate

variable {ν : Measure ℝ} {q R ε a δ k f : ℝ}
    (σ : Scales q R ε) (p : Profile ε ν)

def OddGraph (Z : FullGraph ν) : Prop := ∀ᵐ z ∂ν, Z (-z) = -conj (Z z)

private theorem eliminate_second {x y : ℂ}
    (h : -conj x + Complex.I * (-conj y) = -conj (x + Complex.I * y)) :
    y = 0 := by
  have he : -(Complex.I * conj y) = Complex.I * conj y := by
    apply add_left_cancel (a := -conj x)
    rw [← mul_neg,h,map_add,map_mul,Complex.conj_I]
    ring
  have hz : conj y = 0 := (mul_eq_zero.mp (neg_eq_self.mp he)).resolve_left Complex.I_ne_zero
  simpa using congrArg (fun z : ℂ => conj z) hz

theorem oddGraph_pair_iff (Z : Pair (Graph ν)) :
    OddGraph (graphEquiv σ p Z) ↔ Z.snd = 0 := by
  rw [graphEquiv_apply]
  constructor
  · intro h
    unfold OddGraph at h
    apply graphMap_injective σ p
    rw [map_zero]
    apply Lp.ext
    apply both_pair.mpr
    filter_upwards [h,both_pair.mp (pairGraph_ae σ p Z),
      both_pair.mp (graphMap_ae σ p Z.snd),both_pair.mp (Lp.coeFn_zero ℂ 2 (Band.both ν))]
      with z hz he hg h₀
    rw [he.1,he.2,Band.parity_neg,Band.parity_neg] at hz
    have hy := eliminate_second hz
    simp only [hg.1,hg.2,Band.parity_neg,hy,map_zero,neg_zero,h₀.1,h₀.2,Pi.zero_apply,and_self]
  · intro h
    change OddGraph (graphMap σ p Z.fst + Complex.I • graphMap σ p Z.snd)
    rw [h,map_zero,smul_zero,add_zero]
    unfold OddGraph
    filter_upwards [both_pair.mp (graphMap_ae σ p Z.fst)] with z hz
    rw [hz.1,hz.2,Band.parity_neg]

theorem oddGraph_iff (Z : FullGraph ν) :
    OddGraph Z ↔ ((graphEquiv σ p).symm Z).snd = 0 := by
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using
    oddGraph_pair_iff σ p ((graphEquiv σ p).symm Z)

theorem part_second_zero {N : ℝ → FullGraph ν} (h : ∀ r, OddGraph (Complex.I • N r)) :
    ∀ r, part σ p .second N r = 0 :=
  fun r => (oddGraph_iff σ p _).mp (h r)

variable [IsProbabilityMeasure ν] {N X : ℝ → FullGraph ν} {S : Schedule a 0 δ}
  {U : Graph ν →L[ℝ] Graph ν} {Z : FullGraph ν}

theorem firstSeed_odd (ha : a ≤ 0) (f k : ℝ) (U : Graph ν →L[ℝ] Graph ν)
    (hN : IntervalIntegrable N volume a 0) (h : ∀ r, OddGraph (Complex.I • N r)) :
    OddGraph (firstSeed σ p f k U hN) := by
  rw [oddGraph_iff σ p]
  by_cases hk : k ≤ 7/2
  · rw [firstSeed,ite_eq_left hk]
    change Side.second.proj ((graphEquiv σ p).symm _) = 0
    rw [initial_part,frozenPart,frozen_eq _ _ _ (left_mem_Icc.mpr ha)]
    simp only [Pi.smul_apply,part_second_zero σ p h,smul_zero,map_zero,sub_zero,
      intervalIntegral.integral_zero]
  · rw [firstSeed,ite_eq_right hk,map_zero]; rfl

include σ p in
theorem odd_graph_solution (ha : a ≤ 0) (hk : 0 ≤ k)
    (h : ∀ r, OddGraph (Complex.I • N r))
    (hx : S.GraphSolution q k N a Z X) (hz : OddGraph Z) :
    ∀ t ∈ Icc a 0, OddGraph (X t) := by
  have hs := part_solves σ p .second hk hx
  have hF : (fun r => (S.lam r*k) • part σ p .second N r) = fun _ => 0 := by
    funext r
    rw [part_second_zero σ p h,smul_zero]
  have hZ : Side.second.proj ((graphEquiv σ p).symm Z) = 0 := (oddGraph_iff σ p _).mp hz
  rw [hF,hZ] at hs
  have hA := (S.evolution σ p hk).contA
  have h₀ := left_mem_Icc.mpr ha
  have hi : IntervalIntegrable (fun _ => (0 : Graph ν)) volume a 0 := intervalIntegrable_const
  have hu := solves_unique hA hi h₀ hs (solveInt_solves hA hi h₀ 0)
  intro t ht
  apply (oddGraph_iff σ p _).mpr
  exact (hu ht).trans ((solveInt_zero hA h₀ 0 ht).trans (map_zero _))

end GsqgSingular.WeightedStep
