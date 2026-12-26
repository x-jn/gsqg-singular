/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialInitialScales
public import GsqgSingular.FirstProfileContinuous
public import GsqgSingular.ScalesLimit

@[expose] public section

/-!
# A common compact window, fixed before choosing a finite trial

The bound for order k has two sources. It includes the fixed-scale
mollifier costs of the finitely many strips preceding the regularity
threshold at order k, and a uniform bound from differentiating the
unmollified input at all subsequent strips.
-/

noncomputable section
open Set Real Filter
open scoped ContDiff Topology
namespace GsqgSingular.TrialInitial
open Scales SmoothStability StripMollify

variable {α b first m : ℝ} {W : Field} {C A K : ℕ → ℝ} {i : ℕ}

/-- A condition on one unscaled profile. The threshold is a physical
scale, independent of the row length and of the index selected later. -/
def High (L : ℝ) (threshold C : ℕ → ℝ) (W : Field) : Prop :=
  ∀ k : ℕ, threshold k ≤ L → Bounded k W C

theorem common_cap (hb : 0 < b) (m : ℝ) (K C threshold : ℕ → ℝ) :
    ∃ A : ℕ → ℝ, (∀ k, 1 ≤ A k) ∧ (∀ k, K k ≤ A k) ∧
      ∀ k i : ℕ, ∀ {R : ℝ} {W : Field}, ∀ a : Fit R (blur b m i) (w b i),
      ∀ h : Slice W, High (L b i) threshold C W →
      ∀ z, w b i^k * ‖iteratedFDeriv ℝ k (pack a h).val z‖ ≤ A k := by
  choose N hN using fun k => eventually_atTop.1
    ((tendsto_L hb).eventually (eventually_ge_atTop (threshold k)))
  let E := fun k => ∑ j ∈ Finset.range (N k), fixedBound k (blur b m j)
  refine ⟨fun k => max 1 (max (K k) (max (uniformBound C k) (E k))),
    fun _ => le_max_left _ _,fun _ => le_max_of_le_right (le_max_left _ _),?_⟩
  intro k j R V a h H z
  refine le_max_of_le_right (le_max_of_le_right ?_)
  rcases le_or_gt (N k) j with hj|hj
  · exact le_max_of_le_left (pack_uniform a h (H k (hN k j hj)) z)
  · refine le_max_of_le_right ((pack_fixed a h k z).trans ?_)
    exact Finset.single_le_sum (f := fun n => fixedBound k (blur b m n))
      (fun _ _ => fixedBound_nonneg k (blur_pos _ _ _)) (Finset.mem_range.mpr hj)

def OutputBound (b m : ℝ) (threshold C A : ℕ → ℝ) : Prop :=
  ∀ k i : ℕ, ∀ {R : ℝ} {W : Field}, ∀ a : Fit R (blur b m i) (w b i),
    ∀ h : Slice W, High (L b i) threshold C W →
    ∀ z, w b i^k * ‖iteratedFDeriv ℝ k (pack a h).val z‖ ≤ A k

theorem ready {threshold : ℕ → ℝ} {X : Type*} [TopologicalSpace X] {V : X → Field}
    (hf : 0 < first) (hf' : first ≤ 1)
    (hA : ∀ k, 1 ≤ A k) (hcap : OutputBound b m threshold C A)
    (a : Fit (extent α b i) (blur b m i) (w b i))
    (h : ∀ j, Slice (V j)) (hc : Continuous V.uncurry)
    (hv : ∀ j, High (L b i) threshold C (V j)) :
    TrialUpdate.ready (TrialUpdate.box b first A (i+1)) (fun j => pack a (h j)) := by
  refine ⟨?_,pack_continuous a h hc⟩
  intro j
  refine (TrialUpdate.box_mem hf hf' _).mpr
    ⟨pack_range a (h j),pack_even a (h j),pack_origin a (h j),?_⟩
  intro v
  change w b i ^ v.length * ‖jet v (pack a (h j))‖ ≤ A v.length
  rw [← le_div_iff₀' (pow_pos a.width _)]
  apply (ContinuousMap.norm_le _ (div_nonneg (zero_le_one.trans (hA _))
    (pow_pos a.width _).le)).mpr
  intro x
  exact (FirstProfile.jet_bound _ v x).trans
    ((le_div_iff₀' (pow_pos a.width _)).mpr (hcap _ i a (h j) (hv j) _))

end GsqgSingular.TrialInitial
