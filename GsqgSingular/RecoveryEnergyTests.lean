/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RecoveryEnergyScores

@[expose] public section

/-!
# The finite family of profile tests

Every word is tested in the correct dilated norm. The square test
is indexed only by moving layers. Even for n=0 there is a jet test.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.RecoveryEnergy
open Scales LayerScale FrameChain SmoothStability SmoothLimit FiniteHistory
open Schauder (Window)
open TrialUpdate

variable {α b first c C B m D S : ℝ} {n : ℕ} {Ω : ℕ → Window}
    {z : Trials Ω α b first c C} {y : ℕ → Stage b} {W : ℕ → Path}
    {hα : 1 < α} {hu : α < 2}

abbrev Index (n : ℕ) :=
  (Fin (n+1) × ↥(GlobalEnergy.words 4)) ⊕ Fin n

theorem index_nonempty (n : ℕ) : Nonempty (Index n) :=
  ⟨Sum.inl (0,⟨[],GlobalEnergy.mem_words.mpr (by decide)⟩)⟩

def score (hα : 1 < α) (hu : α < 2) (B D m : ℝ) (n : ℕ)
    (z : Trials Ω α b first c C) (y : ℕ → Stage b) (W : ℕ → Path) : Index n → ℝ → ℝ
  | .inl (j,v) => jetScore hα hu B D n z y j v
  | .inr i => boxScore hα hu B m n z y W i

def Bounds (hα : 1 < α) (hu : α < 2) (B S D m : ℝ) (n : ℕ)
    (z : Trials Ω α b first c C) (y : ℕ → Stage b) (W : ℕ → Path) : Prop :=
  let q := strip hα hu.le B (T_pos b) n z
  (∀ t ∈ Icc 0 S, ∀ j ≤ n, GlobalEnergy.SupBound (span y first t j) 4 (q j t) (Q b j ^ D)) ∧
  ∀ i, i+1 ≤ n → ∀ t ∈ Icc 0 S,
    discrepancy (span y first t (i+1)) (axis y (i+1) t)
      (q (i+1) t) (W i t) (GlobalEnergy.testRadius α b i) ≤ Real.exp (-(Q b (i+1) ^ m))

theorem score_continuous (hα : 1 < α) (hu : α < 2) (B D m : ℝ) (n : ℕ)
    (z : Trials Ω α b first c C) (y : ℕ → Stage b) (hW : ModelContinuous α b n W) :
    ∀ j, ContinuousOn (score hα hu B D m n z y W j) (Icc 0 (T b)) := by
  rintro (⟨j,v⟩|i)
  · exact jetScore_continuous hα hu B D n z y j v
  · exact boxScore_continuous hα hu B m n z y hW i.isLt

theorem bounds_of_scores (hS : S ≤ T b) (hf : 0 < first)
    (h : ∀ j, ∀ t ∈ Icc 0 S, score hα hu B D m n z y W j t ≤ 1) :
    Bounds hα hu B S D m n z y W := by
  refine ⟨?_,?_⟩
  · intro t ht j hj v hv x
    let a : Fin (n+1) := ⟨j,Nat.lt_succ_of_le hj⟩
    let u : ↥(GlobalEnergy.words 4) :=
      ⟨v.reverse,GlobalEnergy.mem_words.mpr (by simpa)⟩
    have ht' := Icc_subset_Icc_right hS ht
    have hδ : 0 < span y first t j :=
      width_pos hf (fun l _ => (y l).F.positive t ht')
    have hh : jetScore hα hu B D n z y j v.reverse t ≤ 1 := h (.inl (a,u)) t ht
    simpa only [List.reverse_reverse] using jetScore_bound ht' hδ hh x
  · intro i hi t ht
    have hh : boxScore hα hu B m n z y W i t ≤ 1 := h (.inr ⟨i,hi⟩) t ht
    rw [boxScore,div_le_iff₀ (Real.exp_pos _),one_mul] at hh
    exact hh

theorem Margins.scores (h : Margins hα hu B S D m n z y W)
    (hS : S ≤ T b) (hf : 0 < first) :
    ∀ j, ∀ t ∈ Icc 0 S, score hα hu B D m n z y W j t ≤ 1/2 := by
  rintro (⟨j,v⟩|i) t ht
  · have ht' := Icc_subset_Icc_right hS ht
    have hδ : 0 < span y first t j :=
      width_pos hf (fun l _ => (y l).F.positive t ht')
    exact jetScore_le ht' hδ (h.1 t ht _ (Nat.le_of_lt_succ j.isLt)).1
      (GlobalEnergy.mem_words.mp v.property)
  · have hh := (h.2 i i.isLt t ht).2.2.1
    change boxScore hα hu B m n z y W i t ≤ 1/2
    rw [boxScore,div_le_iff₀ (Real.exp_pos _),one_div,inv_mul_eq_div]
    exact hh.le

theorem Margins.strict (h : Margins hα hu B S D m n z y W)
    (hS : S ≤ T b) (h₀ : 0 ≤ S) (hf : 0 < first) :
    ∀ j, score hα hu B D m n z y W j S < 1 :=
  fun j => (h.scores hS hf j S (right_mem_Icc.mpr h₀)).trans_lt (by norm_num)

end GsqgSingular.RecoveryEnergy
