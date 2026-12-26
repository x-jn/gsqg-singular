/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialUpdate
public import GsqgSingular.TrialGap

@[expose] public section

/-!
# Closing a finite family of bounds on a physical prefix

The comparison and projection estimates may use all the non-strict
bounds on the entire past. There is no hypothesis of agreement between
two different fixed points or of agreement after the physical prefix.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.TrialUpdate
open FrameChain LayerScale Scales SmoothStability SmoothLimit FiniteHistory
open Schauder (Window)

theorem prefix_bounds {J : Type*} [Finite J] [Nonempty J] {S : ℝ} (E : J → ℝ → ℝ)
    (hc : ∀ j, ContinuousOn (E j) (Icc 0 S)) (h₀ : ∀ j, E j 0 < 1)
    (h : ∀ t ∈ Ioo 0 S, (∀ j, ∀ u ∈ Icc 0 t, E j u ≤ 1) → ∀ j, E j t < 1) :
    ∀ j, ∀ t ∈ Icc 0 S, E j t ≤ 1 := by
  let A := {t | ∀ j, E j t ≤ 1}
  have ha : IsClosed (A ∩ Icc 0 S) := by
    have he : A ∩ Icc 0 S = (Icc 0 S) ∩ ⋂ j, {t | E j t ≤ 1} := by
      ext t
      simp [A, and_comm]
    rw [he, inter_iInter]
    refine isClosed_iInter fun j => ?_
    exact isClosed_Icc.isClosed_le (hc j) continuousOn_const

  suffices hs : Icc 0 S ⊆ A from fun j _ ht => hs ht j
  apply ha.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset (fun j => (h₀ j).le)
  intro t ht hp
  have he : ∀ j, E j t < 1 := by
    rcases ht.1.eq_or_lt with e|hh
    · exact e ▸ h₀
    exact h t ⟨hh,ht.2⟩ fun j _ hx => hp hx j
  rw [← nhdsWithin_Ioc_eq_nhdsGT ht.2]
  have hj : ∀ j, ∀ᶠ u in 𝓝[Ioc t S] t, E j u < 1 := by
    intro j
    have ht' : ContinuousWithinAt (E j) (Ioc t S) t :=
      (hc j t (Ico_subset_Icc_self ht)).mono (fun _ hu => ⟨ht.1.trans hu.1.le,hu.2⟩)
    exact ht'.eventually (gt_mem_nhds (he j))
  exact mem_of_superset (eventually_all.mpr hj) (fun _ hu j => (hu j).le)

variable {W : ℕ → Window} {α b first c C B D s : ℝ} {n : ℕ} {g : Lengths}
  {x : Trials W α b first c C} (hα : 1 < α) (hu : α < 2)

theorem physical_le {s t : ℝ} (h : physical hα hu n B x s) (ht : 0 < t) (h' : t ≤ s) :
    physical hα hu n B x t :=
  ⟨h.1.mono (Icc_subset_Icc_right h'), Lifetime.restrict h.2 ht h'⟩

theorem strip_at_zero (hW : ∀ i, (0 : Point) ∈ (W i).plateau)
    {t : ℝ} (ht : t ∈ Icc 0 (T b)) (i : ℕ) :
    strip hα hu.le B (T_pos b) n x i t 0 = 1 := by
  let t' : Icc 0 (T b) := ⟨t,ht⟩
  let t₀ : Icc 0 (T b) := ⟨0,left_mem_Icc.mpr (T_pos _).le⟩
  let φ := Clock.clockFlow hα hu.le B (T_pos b) (datum n x) t' t₀
  have h : φ 0 = -φ 0 := by
    simpa only [neg_zero] using Clock.clockFlow_odd hα hu.le B (T_pos b) (datum_even n x) t' t₀ 0
  have hz : φ 0 = 0 := by
    have hh : (2:ℝ) • φ 0 = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp h
    exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
  have he : strip hα hu.le B (T_pos b) n x i t = (Schauder.profile x i).val ∘ φ :=
    Clock.clockPassive_pullback hα hu.le B (T_pos b) (datum n x) (Schauder.profile x i) t'
  rw [he, Function.comp_apply,hz]
  exact (x.1 i).property.2.2.1 _ (hW i)

def axis (y : ℕ → Stage b) : ℕ → ℝ → Point
  | 0, _ => (1,0)
  | i+1, t => (y i).F.e t

theorem axis_unit (y : ℕ → Stage b) (i : ℕ) {t : ℝ} (ht : t ∈ Icc 0 (T b)) :
    MovingFrame.dot (axis y i t) (axis y i t) = 1 := by
  cases i with
  | zero => simp [axis,MovingFrame.dot]
  | succ j => exact (y j).F.unit t ht


/-- The threshold for the squared error in the rectangle is numerical. -/
theorem recover_by_improvement (hW : ∀ i, (0 : Point) ∈ (W i).plateau)
    (hf : 0 < first) (y : ℕ → Stage b) {c' C' : ℝ} (hg : Growth b c' C' n (lengths y))
    {J : Type*} [Finite J] [Nonempty J] (E : J → ℝ → ℝ)
    (hc : ∀ j, ContinuousOn (E j) (Icc 0 (T b))) (h₀ : ∀ j, E j 0 < 1)
    (himprove : ∀ t ∈ Ioc 0 (T b), physical hα hu n B x t →
      (∀ j, ∀ u ∈ Icc 0 t, E j u ≤ 1) →
      (∀ j, E j t < 1) ∧
      (∀ u ∈ Icc 0 t, controlled b first D n (lengths y)
        (strip hα hu.le B (T_pos b) n x) u) ∧
      TrialGap.small (strip hα hu.le B (T_pos b) n x n t)
        (axis y n t) (width b first (lengths y) n t)) :
    recovery hα hu b first D (1/2) 3 n B x (lengths y) := by
  intro s hs hp
  have hall := prefix_bounds E (fun j => (hc j).mono (Icc_subset_Icc_right hs.2)) h₀
    (fun t ht hh => (himprove t ⟨ht.1,ht.2.le.trans hs.2⟩
      (physical_le hα hu hp ht.1 ht.2.le) hh).1)
  obtain ⟨_,hbound,hsmall⟩ := himprove s hs hp hall
  refine ⟨hbound,?_⟩
  rintro rfl
  have ht := right_mem_Icc.mpr (T_pos b).le
  exact TrialGap.loss (axis_unit y n ht) (hg.width hf le_rfl ht)
    (strip_regular hα hu.le B (T_pos b) n x n ht).1.continuous
    (strip_max hα hu.le B (T_pos b) n hW x n ht) (strip_at_zero hα hu hW ht n) hsmall

end GsqgSingular.TrialUpdate
