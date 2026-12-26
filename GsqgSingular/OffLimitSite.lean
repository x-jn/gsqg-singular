/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OffLimitSingular
public import GsqgSingular.ObservedSpec

@[expose] public section

/-! # The exact regular set of a single maximal solution -/

noncomputable section
open Filter Set Metric
open scoped ContDiff Topology
namespace GsqgSingular.OffCenter

open scoped NNReal

set_option maxHeartbeats 1000000

/-- Extract regularity, the singular locus and uniform convergence
on compacta without changing the solution or its terminal fields.
The scalar in the limits is the original preterminal trajectory. -/
theorem regular_locus {α T : ℝ} (ha : 1 < α) (hu : α ≤ 2)
    (hs : SpatialBreakdownAt α T) :
    ∃ (f : Field) (θ : Path) (u : Velocity) (z : Field) (E M : ℝ),
      PointHistory α T f θ u z E M ∧
      SpatiallySmooth T (fun t => if t < T then θ t else z) ∧ VectorSmooth T u ∧
      (∀ x : Point,
        (DifferentiableAt ℝ (fderiv ℝ z) x ↔ x ∉ range lattice) ∧
        (ContDiffAt ℝ 2 z x ↔ x ∉ range lattice) ∧
        (ContDiffAt ℝ ∞ z x ↔ x ∉ range lattice) ∧
        ((∃ L : ℝ≥0, ∃ W ∈ 𝓝 x, LipschitzOnWith L (u T) W) ↔ x ∉ range lattice) ∧
        (ContDiffAt ℝ 1 (u T) x ↔ x ∉ range lattice) ∧
        (ContDiffAt ℝ ∞ (u T) x ↔ x ∉ range lattice)) ∧
      ∀ K : Set Point, IsCompact K → K ⊆ (range lattice)ᶜ → ∀ m : ℕ,
        TendstoUniformlyOn (fun t => iteratedFDeriv ℝ m (θ t))
          (iteratedFDeriv ℝ m z) (𝓝[<] T) K ∧
        TendstoUniformlyOn (fun t => iteratedFDeriv ℝ m (u t))
          (iteratedFDeriv ℝ m (u T)) (𝓝[<] T) K := by
  obtain ⟨f,θ,u,z,E,M,h,hreg,hcts⟩ := hs
  let F : Path := fun t => if t < T then θ t else z
  have he : F T = z := by simp [F]
  have ht : 0 < T := h.2.2.2.2.2.1
  have hs : SpatiallySmooth T F :=
    ⟨fun t h₁ x h₂ => (hreg t h₁ x h₂).1,fun m => (hcts m).1⟩
  have hv : VectorSmooth T u :=
    ⟨fun t h₁ x h₂ => (hreg t h₁ x h₂).2,fun m => (hcts m).2⟩
  refine ⟨f,θ,u,z,E,M,h,hs,hv,?_,?_⟩
  · obtain ⟨_,_,_,_,pz,_,_,pu,_,_,_,_,hn,hl⟩ := h.1
    have hp : Periodic (F T) := by rw [he]; exact pz
    have hc : ¬ StripLimit.CriticalAtZero α (F T) := by rw [he]; exact hn
    intro x
    refine ⟨?_,?_,?_,hv.lipschitz_iff ht.le pu hl x,
      hv.once_iff ht.le pu hl x,hv.terminal_iff ht.le pu hl x⟩
    · simpa only [he] using hs.gradient_iff ht.le ha hu hp hc x
    · simpa only [he] using hs.twice_iff ht.le ha hu hp hc x
    · simpa only [he] using hs.terminal_iff ht.le ha hu hp hc x
  intro K hK hk m
  refine ⟨?_,hv.compact ht hK hk m⟩
  have hc := hs.compact ht hK hk m
  rw [he] at hc
  intro V hV
  filter_upwards [self_mem_nhdsWithin,hc V hV] with t h₁ h₂
  rw [show F t = θ t from ite_eq_left (show t < T from h₁)] at h₂
  exact h₂

end GsqgSingular.OffCenter
