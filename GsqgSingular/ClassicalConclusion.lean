/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.ClassicalTrace
public import GsqgSingular.ClassicalUnique
public import GsqgSingular.Regular

@[expose] public section

/-! # Prescribed loss of smoothness in a unique classical solution -/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular

variable {α T E M : ℝ} {f z : Field} {θ : Path} {u : Velocity}
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

theorem PointHistory.closed_uniqueness (h : PointHistory α T f θ u z E M)
    (hd : ClosedTrace.Traces α T θ u z) (ha : 1 < α) (hu : α ≤ 2) :
    let F := fun t => if t < T then θ t else z
    ClassicalSolution α f T F u ∧
    (∀ S ψ v, ClassicalSolution α f S ψ v →
      EqOn ψ F (Icc 0 (min S T)) ∧ EqOn v u (Icc 0 (min S T))) ∧
    ∀ S ψ v, ClassicalSolution α f S ψ v → T ≤ S →
      ¬ DifferentiableAt ℝ (v T) 0 := by
  let F := fun t => if t < T then θ t else z
  have hcl := h.classical hd
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hs,_⟩ := h
  have huniq (S ψ v) (k : ClassicalSolution α f S ψ v) :
      EqOn ψ F (Icc 0 (min S T)) ∧ EqOn v u (Icc 0 (min S T)) := by
    apply hcl.coincide k
    intro t ht
    obtain ⟨hts,htt⟩ := lt_min_iff.mp ht.2
    have hpair := classical_uniqueness ha hu (hs t ⟨ht.1,htt⟩) (k.restrict ht.1 hts.le)
    have he : t ∈ Icc 0 t := right_mem_Icc.mpr ht.1.le
    exact ⟨(hpair.1 he).trans (ite_eq_left htt).symm,hpair.2 he⟩
  refine ⟨hcl,huniq,fun S ψ v k hT => ?_⟩
  rw [(huniq S ψ v k).2 (show T ∈ Icc 0 (min S T) from
    ⟨hcl.positive.le,le_min hT le_rfl⟩)]
  exact hd.2.2.2.2.2.2.2.1

theorem classical_breakdown (α : ℝ) (ha : 1 < α) (hu : α < 2) (T : ℝ) (hp : 0 < T) :
    ClassicalBreakdownAt α T := by
  obtain ⟨f,θ,u,z,E,M,h,hd⟩ := regular_breakdown α ha hu T hp
  exact ⟨f,θ,u,z,E,M,h,hd,h.closed_uniqueness hd ha hu.le⟩

end GsqgSingular
