/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphTail
public import Mathlib.Analysis.Normed.Group.FunctionSeries

@[expose] public section

/-!
# Comparing different time weights without identifying their Banach spaces

At a fixed degree the full convolution is a uniformly convergent sum of
continuous coefficient paths. Its majorant is a product of exponential
tails. This argument uses no derivative bound on the physical cutoff.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 750000
open Set
open scoped ENNReal
namespace GsqgSingular.SlowGraph.Parameter
open Causal Horizontal Horizontal.Capped Horizontal.VerticalJet

variable {Z : Type*} [TopologicalSpace Z] {ι : Type*} [Fintype ι]
    {T r b : ℝ} {G : Grid} {m : ℕ} {E : Set ℝ} [CompactSpace E]
    {U : Z → ι → Weights (Time T)} {W : Z → Weights (Time T)}

theorem tuple_tail (G : Grid) (_hr : 0 ≤ r) :
    Summable (fun k : ι → ℤ => ∏ i, tail G r (k i)) := by
  have h := (tuple_sum (f := fun _ : ι => tail G r)
    (fun _ => (tail_summable G r).norm)).1
  exact h.of_norm

theorem continuous_operator (F : ∀ z, Family G (U z) (W z) E m)
    (u : ∀ z i, Space G ∞ (U z i) E m)
    (hf : ∀ k, Continuous fun z => (F z).symbol k (paths (u z) k))
    (hb : ∀ z, (F z).cost ≤ b) (hb' : 0 ≤ b)
    (hr : 0 ≤ r) (hu : ∀ z i j (t : Time T),
      A ((U z i).ω t) (G.freq j) (coeff (u z i) j t) ≤ tail G r j) (j : ℤ) :
    Continuous fun z => coeff ((F z).operator ∞ (u z)) j := by
  let g := fun (k : ι → ℤ) z =>
    if j = ∑ i, k i then (F z).symbol k (paths (u z) k) else 0
  have hc (k : ι → ℤ) : Continuous (g k) := by
    by_cases h : j = ∑ i, k i
    · simpa only [g,h,↓reduceIte] using hf k
    · simp only [g,h,↓reduceIte]
      exact continuous_const
  have hnorm (k : ι → ℤ) : 0 ≤ b * ∏ i, tail G r (k i) :=
    mul_nonneg hb' (Finset.prod_nonneg fun _ _ => tail_nonneg hr _)

  have hd (k : ι → ℤ) (z : Z) : ‖g k z‖ ≤ b * ∏ i, tail G r (k i) := by
    by_cases h : j = ∑ i, k i
    · rw [show g k z = (F z).symbol k (paths (u z) k) by simp only [g,h,↓reduceIte]]
      refine (ContinuousMap.norm_le _ (hnorm k)).mpr fun t => ?_
      refine ((norm_le_A ((W z).ω_pos t).le _ _).trans
        ((F z).bound k (paths (u z) k) t)).trans ?_
      exact mul_le_mul (hb z) (Finset.prod_le_prod₀
        (fun i _ => A_nonneg ((U z i).ω_pos t).le _ _) (fun i _ => hu z i (k i) t))
        (Finset.prod_nonneg fun i _ => A_nonneg ((U z i).ω_pos t).le _ _) hb'
    · simpa only [g,h,↓reduceIte,norm_zero] using hnorm k
  exact (continuous_tsum hc ((tuple_tail (ι := ι) G hr).mul_left b) hd).congr
    fun z => ((F z).coefficient (u z) j).tsum_eq

end GsqgSingular.SlowGraph.Parameter
