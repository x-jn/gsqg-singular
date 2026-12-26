/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.ClassicalJoint
public import GsqgSingular.ClassicalEnergy

@[expose] public section

/-! # The scalar on the last face is a classical solution with continuous drift -/

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace GsqgSingular

variable {α T S E M : ℝ} {f z : Field} {θ ψ : Path} {u v : Velocity}

set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

theorem PointHistory.classical (h : PointHistory α T f θ u z E M)
    (hd : ClosedTrace.Traces α T θ u z) :
    ClassicalSolution α f T (fun t => if t < T then θ t else z) u := by
  let F := fun t => if t < T then θ t else z
  obtain ⟨o,_,_,_,hi,hT,_,_,_,_,_,hs,_⟩ := h
  obtain ⟨_,_,_,hz,hper,hl,hv,hvp,_,_,_,hend,_⟩ := o
  have hreg (t : ℝ) (ht : t ∈ Icc 0 T) :
      ContDiff ℝ 1 (F t) ∧ Periodic (F t) ∧ Periodic (u t) ∧ VelocityLaw α (F t) (u t) ∧
      ∀ x, HasDerivWithinAt (fun r => F r x) (-(fderiv ℝ (F t) x (u t x))) (Icc 0 T) t := by
    rcases ht.2.eq_or_lt with he|he
    · subst t
      rw [show F T = z by simp [F]]
      exact ⟨hz,hper,hvp,hl,fun x => (hend x).mono Icc_subset_Iic_self⟩
    obtain ⟨r,hr,hr'⟩ := exists_between he
    have hh := hs r ⟨ht.1.trans_lt hr,hr'⟩
    have htr : t ∈ Icc 0 r := ⟨ht.1,hr.le⟩
    have hf (s : ℝ) (h' : s ∈ Icc 0 r) : F s = θ s := ite_eq_left (h'.2.trans_lt hr')
    rw [hf t htr]
    refine ⟨(Lifetime.slice hh htr).1.of_le (by simp),hh.periodic _ htr,
      hh.velocityPeriodic _ htr,hh.law _ htr,fun x => ?_⟩
    have hder : HasDerivWithinAt (fun s => F s x)
        (-(fderiv ℝ (θ t) x (u t x))) (Icc 0 r) t :=
      (hh.transport _ htr x).congr_of_mem (fun s h' => congrFun (hf s h') x) htr
    apply hder.mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)]
      with s hs hs'
    exact ⟨hs.1,hs'.le⟩
  have hh := fun t ht => (hreg t ht).2.2.2.2
  exact ⟨hT,by simpa only [ite_eq_left hT] using hi,
    ClosedTrace.joint_C1 hT (fun t ht => (hreg t ht).1) hd.2.1 hv hh,
    hv,fun t ht => (hreg t ht).2.1,fun t ht => (hreg t ht).2.2.1,
    fun t ht => (hreg t ht).2.2.2.1,hh⟩

theorem ClassicalSolution.coincide (h : ClassicalSolution α f T θ u)
    (k : ClassicalSolution α f S ψ v)
    (he : ∀ t ∈ Ioo 0 (min S T), ψ t = θ t ∧ v t = u t) :
    EqOn ψ θ (Icc 0 (min S T)) ∧ EqOn v u (Icc 0 (min S T)) := by
  let I := Icc 0 (min S T)
  have hl : I ⊆ Icc 0 S := Icc_subset_Icc_right (min_le_left _ _)
  have hr : I ⊆ Icc 0 T := Icc_subset_Icc_right (min_le_right _ _)
  have hd : I ⊆ closure (Ioo 0 (min S T)) := by
    rw [closure_Ioo (lt_min k.positive h.positive).ne]
  have lift {E : Type} [TopologicalSpace E] {F : ℝ → Point → E} {R : ℝ}
      (hF : ContinuousOn F.uncurry (Icc 0 R ×ˢ (univ : Set Point))) (hR : I ⊆ Icc 0 R) :
      ContinuousOn F I :=
    continuousOn_pi.mpr (fun _ =>
      hF.comp (continuousOn_id.prodMk continuousOn_const) (fun _ ht => ⟨hR ht,trivial⟩))
  exact ⟨EqOn.of_subset_closure (fun t ht => (he t ht).1)
      (lift k.regular.continuousOn hl) (lift h.regular.continuousOn hr) Ioo_subset_Icc_self hd,
    EqOn.of_subset_closure (fun t ht => (he t ht).2)
      (lift k.continuous hl) (lift h.continuous hr) Ioo_subset_Icc_self hd⟩

end GsqgSingular
