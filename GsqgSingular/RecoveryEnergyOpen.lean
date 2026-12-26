/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RecoveryEnergyTwoTime
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Order.ProjIcc

@[expose] public section

/-!
# Opening the geometric tests using exact transport

A compact set is tested at the new time after pulling it back to the old
time. Only the old closed support enters the open predicate.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.RecoveryEnergy
open Scales LayerScale FrameChain SmoothStability SmoothLimit FiniteHistory
open Schauder (Window)
open TrialUpdate

namespace Geometry
open TrialYoung (rect)

theorem compact_eventually {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set Y} (hk : IsCompact K) {O : Set (X × Y)} (ho : IsOpen O)
    (t : X) (ht : ∀ x ∈ K, (t,x) ∈ O) :
    ∀ᶠ s in 𝓝 t, ∀ x ∈ K, (s,x) ∈ O := by
  have hp : {t} ×ˢ K ⊆ O := by
    rintro ⟨s,x⟩ ⟨hs,hx⟩
    obtain rfl : s = t := hs
    exact ht x hx
  obtain ⟨_,_,hu,_,htu,hkv,huv⟩ := generalized_tube_lemma isCompact_singleton hk ho hp
  filter_upwards [hu.mem_nhds (htu (mem_singleton t))] with s hs
  exact fun x hx => huv ⟨hs,hkv hx⟩

variable {α b c C first B S : ℝ} {n : ℕ} {Ω : ℕ → Window}
  {z : Trials Ω α b first c C} {y : ℕ → Stage b} {hα : 1 < α} {hu : α < 2}
  {t : Time b}

theorem plateau_eventually (hi : Inside hα hu B n z y t) (j : Fin (n+1)) :
    ∀ᶠ s : Time b in 𝓝 t, ∀ x ∈ rect (horizontal α b first j) (1/2),
      strip hα hu.le B (T_pos b) n z j s (frameAt first y j s x) = 1 := by
  let f := strip hα hu.le B (T_pos b) n z j t - 1
  let Φ := fun p : Time b × Point =>
    carry hα hu B n z p.1 t (frameAt first y j p.1 p.2)
  have hc : Continuous Φ := (carry_continuous hα hu B n z t).comp
    (continuous_fst.prodMk (((frame_continuous first y j).comp continuous_fst).clm_apply
      continuous_snd))
  have he := compact_eventually (TrialYoung.rect_compact (horizontal α b first j) (1/2))
    ((isClosed_tsupport f).isOpen_compl.preimage hc) t (by
      intro x hx
      change carry hα hu B n z t t (frameAt first y j t x) ∉ tsupport f
      rw [carry_self]
      exact (hi j).1 x hx)
  filter_upwards [he] with s hs
  intro x hx
  have h0 : f (Φ (s,x)) = 0 := image_eq_zero_of_notMem_tsupport (hs x hx)
  rw [← carry_strip hα hu B n z j s t]
  change strip hα hu.le B (T_pos b) n z j t (Φ (s,x)) - 1 = 0 at h0
  exact sub_eq_zero.mp h0

theorem nested_eventually (hf : 0 < first) (hi : Inside hα hu B n z y t)
    (j : Fin (n+1)) :
    ∀ᶠ s : Time b in 𝓝 t, ∀ x ∈ cell, TrialYoung.younger hα hu.le B n z j s x = 0 ∨
      |(coordAt first y j s x).1| ≤ Xmax α b first j ∧
      |(coordAt first y j s x).2| ≤ Ymax b j := by
  let f := TrialYoung.younger hα hu.le B n z j t
  let Φ := fun p : Time b × Point => carry hα hu B n z p.1 t p.2
  have hΦ : Continuous Φ := carry_continuous hα hu B n z t
  let Z := fun p : Time b × Point => coordAt first y j p.1 p.2
  have hc : Continuous Z :=
    ((coord_continuous hf y j).comp continuous_fst).clm_apply continuous_snd
  let O := {p : Time b × Point | Φ p ∉ tsupport f ∨
    |(Z p).1| < Xmax α b first j ∧ |(Z p).2| < Ymax b j}
  have ho : IsOpen O := ((isClosed_tsupport f).isOpen_compl.preimage hΦ).union
    ((isOpen_lt hc.fst.abs continuous_const).inter (isOpen_lt hc.snd.abs continuous_const))
  have he := compact_eventually Gradient.cell_compact ho t (by
    intro x hx
    refine or_iff_not_imp_left.mpr ?_
    have heq : Φ (t,x) = x := carry_self hα hu B n z t x
    intro h
    have hs : Φ (t,x) ∈ tsupport f := not_not.mp h
    rw [heq] at hs
    exact (hi j).2 x hx hs)
  filter_upwards [he] with s hs
  intro x hx
  rcases hs x hx with h0|⟨h₁,h₂⟩
  · left
    rw [← carry_younger hα hu B n z j s t]
    exact image_eq_zero_of_notMem_tsupport h0
  · exact Or.inr ⟨h₁.le,h₂.le⟩

theorem Inside.neighborhood (hi : Inside hα hu B n z y t) (hf : 0 < first) :
    {s | Good hα hu B n z y s} ∈ 𝓝 t := by
  change ∀ᶠ s in 𝓝 t, Good hα hu B n z y s
  unfold Good
  exact eventually_all.mpr fun j =>
    (plateau_eventually hi j).and (nested_eventually hf hi j)

theorem good_prefix (hf : 0 < first) (hS : S ≤ T b)
    (h : ∀ t ∈ Icc 0 S, ∀ ht : t ∈ Icc 0 (T b), Good hα hu B n z y ⟨t,ht⟩) :
    Plateaus hα hu B S n z y ∧ Nested hα hu B S n z y := by
  refine ⟨?_,?_,?_⟩
  · intro t ht j hj x hx hy
    exact (h t ht (Icc_subset_Icc_right hS ht) ⟨j,Nat.lt_succ_of_le hj⟩).1 x
      ((TrialYoung.rect_mem x).mpr ⟨hx,hy⟩)
  · intro s hs x hx hn
    have h₀ := ((h s hs (Icc_subset_Icc_right hS hs) ⟨0,Nat.succ_pos n⟩).2 x hx).resolve_left hn
    have h' : |(coord (1,0) first x).2| ≤ 1/8 := h₀.2
    have he : coord (1,0) first x = first⁻¹ • x := by
      change first⁻¹ • MovingFrame.transpose (1,0) x = _
      simp [MovingFrame.transpose_apply,MovingFrame.dot,MovingFrame.J_apply]
    rw [he,Prod.smul_snd,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hf),
      inv_mul_le_iff₀ hf] at h'
    exact h'.trans_eq (by ring)
  · intro s hs i hi x hx hn
    exact ((h s hs (Icc_subset_Icc_right hS hs)
      ⟨i+1,Nat.lt_succ_of_le hi⟩).2 x hx).resolve_left hn

/-- The sign test explicitly treats both degenerate sets, so it never
uses the value assigned to the distance from the empty set. -/
theorem signed_score {X : Type*} [MetricSpace X] {s : Set X} (hs : IsClosed s) :
    ∃ E : X → ℝ, Continuous E ∧ (∀ x, E x ≤ 1 → x ∈ s) ∧
      ∀ x, s ∈ 𝓝 x → E x < 1 := by
  by_cases hn : s.Nonempty
  · by_cases hc : sᶜ.Nonempty
    · refine ⟨fun x => 1 + Metric.infDist x s - Metric.infDist x sᶜ,
        (continuous_const.add (Metric.continuous_infDist_pt s)).sub
          (Metric.continuous_infDist_pt _),?_,?_⟩
      · intro x hx
        by_contra h
        have h0 := (hs.notMem_iff_infDist_pos hn).mp h
        change 1 + Metric.infDist x s - Metric.infDist x sᶜ ≤ 1 at hx
        rw [Metric.infDist_zero_of_mem (show x ∈ sᶜ from h)] at hx
        linarith
      · intro x hx
        change 1 + Metric.infDist x s - Metric.infDist x sᶜ < 1
        rw [Metric.infDist_zero_of_mem (mem_of_mem_nhds hx)]
        have hi := mem_interior_iff_mem_nhds.mpr hx
        rw [interior_eq_compl_closure_compl] at hi
        linarith [(Metric.infDist_pos_iff_notMem_closure hc).mp hi]
    · exact ⟨fun _ => 0,continuous_const,
        fun x _ => Classical.byContradiction fun h => hc ⟨x,h⟩,fun _ _ => zero_lt_one⟩
  · exact ⟨fun _ => 2,continuous_const,fun _ h => False.elim (by norm_num at h),
      fun x h => False.elim (hn ⟨x,mem_of_mem_nhds h⟩)⟩

theorem geometry_score (hα : 1 < α) (hu : α < 2) (B : ℝ) (n : ℕ)
    (z : Trials Ω α b first c C) (y : ℕ → Stage b) (hf : 0 < first) :
    ∃ E : ℝ → ℝ, Continuous E ∧
      (∀ t : Time b, E t ≤ 1 → Good hα hu B n z y t) ∧
      ∀ t : Time b, Inside hα hu B n z y t → E t < 1 := by
  obtain ⟨F,hF,hs,hi⟩ := signed_score (good_closed hα hu B n z y hf)
  refine ⟨F ∘ projIcc 0 (T b) (T_pos b).le,hF.comp continuous_projIcc,?_,?_⟩
  · rintro ⟨t,ht⟩
    rw [Function.comp_apply,projIcc_of_mem _ ht]
    exact hs _
  · rintro ⟨t,ht⟩ h
    rw [Function.comp_apply,projIcc_of_mem _ ht]
    exact hi _ (h.neighborhood hf)

end Geometry
end GsqgSingular.RecoveryEnergy
