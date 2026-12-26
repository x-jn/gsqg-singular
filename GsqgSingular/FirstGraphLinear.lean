/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstGraphPrice

@[expose] public section

/-!
# Lifting the selected response to the complete first lattice

The solver estimates are tested mode by mode on every input coefficient.
The full weighted bound, path existence, subtraction identity and
continuity on the original Banach space are consequences. No high
frequency truncation is used.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set
namespace GsqgSingular.FirstGraph.Scale
open Horizontal Horizontal.VerticalJet Propagator WeightedStep
open Horizontal.Capped (Grid)

variable (p : Scale) {G : Grid} {E : Set ℝ} [CompactSpace E] {M : ℕ}
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ι : Jet E M →L[ℝ] H) {C K : ℝ}

abbrev Modes (E : Set ℝ) [CompactSpace E] (M : ℕ) :=
  ℝ → C(p.I,Jet E M) → C(p.I,Jet E M)

def Estimates (K : ℝ) (F : p.Modes E M) : Prop :=
  ∀ k f, LinearEstimates M p.L 1 p.T K 0 k (p.L^78 * p.energy ι k f) 0
    (p.energy ι k (F k f)) (fun j => p.L^78 * p.jet k f j) (p.jet k (F k f))

variable (hc : 0 ≤ C) (hι : Dominated ι C)
    (hM : (M:ℝ)+1 ≤ p.L) (hT : p.T ≤ p.L^41) (hK : 0 ≤ K)
    {F : p.Modes E M} (hf : p.Estimates ι K F)
    (hd : ∀ k f g, F k (f-g) = F k f - F k g)

section
include hc hι hM hT hK hf

theorem linear_sum (u : p.Path G E M) :
    let x := fun i => F (G.freq i) (p.mode u i)
    Summable (fun i => p.total ι (G.freq i) (x i)) ∧
    (∑' i, p.total ι (G.freq i) (x i)) ≤ cost M K 1 * p.bill ι u := by
  intro x
  refine lattice_step (u := -p.T) (s := univ) (ξ := G.freq)
    (S := p.T) (U := 1) (C := K) (P := 1) (D := 0)
    (g := p.a ι u) (A := p.aj u) (b := fun _ => 0) (F := x)
    (ι := ι) (ρ := p.ρ) (v := p.v) (w := p.w)
    (neg_nonpos.mpr p.duration.le) p.large hM ⟨le_rfl,one_le_pow₀ p.one_le⟩
    (by simpa using hT) hK le_rfl ?_ (p.price_bounds ι hc hι u).1 ?_ ?_
  · exact fun i => ⟨p.a_nonneg _ _ _,le_rfl,fun _ _ => p.aj_nonneg _ _ _⟩
  · exact fun i h => False.elim (h (mem_univ _))
  · exact fun _ _ => hf _ _

include hd in
theorem lift (G : Grid) :
    ∃ A : p.Path G E M → p.Path G E M,
      (∀ u i, p.mode (A u) i = F (G.freq i) (p.mode u i)) ∧
      (∀ u v, A (u-v) = A u - A v) ∧
      (∀ u, p.mass ι (A u) ≤ cost M K 1 * p.bill ι u) ∧
      Continuous A := by
  have h (u : p.Path G E M) :=
    p.realize ι (G := G) (F := fun i => F (G.freq i) (p.mode u i))
      (p.linear_sum ι hc hι hM hT hK hf u).1
  choose A hA using h
  have hs (u v : p.Path G E M) : A (u-v) = A u - A v := by
    apply p.ext
    intro i
    rw [hA,p.mode_sub,p.mode_sub,hd,hA,hA]
  have hb (u : p.Path G E M) : p.mass ι (A u) ≤ cost M K 1 * p.bill ι u := by
    simp only [mass,item,hA]
    exact (p.linear_sum ι hc hι hM hT hK hf u).2
  refine ⟨A,hA,hs,hb,?_⟩
  have hk := cost_nonneg M K 1
  have hl := (p.lowerCost_pos M).le
  have hu := p.sourceCost_nonneg M hc
  refine (LipschitzWith.of_dist_le_mul
    (K := ⟨p.lowerCost M * (cost M K 1 * p.sourceCost M C),
      mul_nonneg hl (mul_nonneg hk hu)⟩) ?_).continuous
  intro u v
  rw [dist_eq_norm,dist_eq_norm,← hs]
  change ‖A (u-v)‖ ≤ p.lowerCost M * (cost M K 1 * p.sourceCost M C) * ‖u-v‖
  rw [mul_assoc,mul_assoc (cost M K 1)]
  exact (p.norm_le ι hc hι _).trans (mul_le_mul_of_nonneg_left
    ((hb _).trans (mul_le_mul_of_nonneg_left (p.price_bounds ι hc hι _).2 hk)) hl)

end

end GsqgSingular.FirstGraph.Scale
