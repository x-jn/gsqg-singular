/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.LatticeConvergence
public import GsqgSingular.Horizontal.LatticeGraph

@[expose] public section

/-!
# Joint continuity of a parameterized lattice family in the full summable norm
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set
open scoped ENNReal

open Filter
open scoped Topology
namespace GsqgSingular.LateGraph.Moving.Stretch
open Horizontal Horizontal.VerticalJet Horizontal.Capped

variable {ι : Type*} [Fintype ι] {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {Z : Type*} [TopologicalSpace Z] {G : Grid} {J : ℝ≥0∞} {W : Weights T}
    {U : ι → Weights T} {E : Set ℝ} [CompactSpace E] {m : ℕ} {B : ℝ}

/-- Continuity on a fixed input follows from domination by its own
convolution majorant. No frequency gap is needed. -/
theorem continuous_fixed (F : Z → Family G U W E m)
    (hF : ∀ z, (F z).cost ≤ B)
    (v : ∀ i, Space G J (U i) E m)
    (hc : ∀ k, Continuous fun z => (F z).symbol k (paths v k)) :
    Continuous fun z => (F z).operator J v := by
  let f := fun k z => (F z).term v k
  have h (k : ι → ℤ) : Continuous (f k) :=
    (place_continuous G J W (∑ i, k i)).comp (hc k)
  have ht (k : ι → ℤ) (z : Z) : ‖f k z‖ ≤ B * major v k :=
    ((F z).term_bound v k).trans (mul_le_mul_of_nonneg_right (hF z)
      (major_nonneg v k))
  exact (continuous_tsum h ((major_sum v).summable.mul_left B) ht).congr
    (fun z => ((F z).hasSum v).tsum_eq)

/-- Continuity in both the parameters and the tuple. The finite degree
bound may depend arbitrarily on the arity. -/
theorem continuous_family (F : Z → Family G U W E m)
    (hF : ∀ z, (F z).cost ≤ B)
    (hc : ∀ k v, Continuous fun z => (F z).symbol k v)
    {u : Z → ∀ i, Space G J (U i) E m} (hu : Continuous u) :
    Continuous fun z => (F z).operator J (u z) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hf := (continuous_fixed F hF (u x) (fun k => hc k _)).continuousAt (x := x)
  let c := fun z => B * Fintype.card ι *
    max ‖u z‖ ‖u x‖ ^ (Fintype.card ι - 1) * ‖u z - u x‖
  have hd : Tendsto (fun z => (F z).operator J (u z) - (F z).operator J (u x))
      (𝓝 x) (𝓝 0) := by
    refine squeeze_zero_norm' (a := c) (Eventually.of_forall fun z => ?_) ?_
    · refine (((F z).operator J).norm_image_sub_le (u z) (u x)).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (le_max_of_le_left (norm_nonneg _)) _)
      exact mul_le_mul_of_nonneg_right (((F z).operator_norm J).trans (hF z))
        (Nat.cast_nonneg _)
    · have h : Continuous c := (continuous_const.mul
        ((hu.norm.max continuous_const).pow _)).mul (hu.sub continuous_const).norm
      simpa only [c,sub_self,norm_zero,mul_zero] using h.tendsto x
  simpa only [sub_add_cancel,zero_add,ContinuousAt] using hd.add hf

end GsqgSingular.LateGraph.Moving.Stretch
