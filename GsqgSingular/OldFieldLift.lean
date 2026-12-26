/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentDuhamelBound
public import GsqgSingular.FlowTorus
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# A common periodic lift for short chords

A pair of points at distance at most two in the periodic copies of a
unit ball always comes from the same copy. Equivariance of the flow
then supplies a single translation for every point of every joining
segment, for both earlier and later times.
-/

noncomputable section
open Set
namespace GsqgSingular.OldField
open TorusFlow BareTangent

variable {x y : Point} {k j : Mode} {S : Set Point} {T : ℝ}
  {U : Velocity} {V : Point → Point} {P : ℝ → Set Point}

def copies (S : Set Point) : Set Point := {x | ∃ k, x-lattice k ∈ S}

theorem mem_tile (hx : ‖x‖ ≤ 3) : x ∈ FlowTorus.tile := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at hx
  have h₁ := abs_lt.mp (hx.1.trans_lt Real.pi_gt_three)
  have h₂ := abs_lt.mp (hx.2.trans_lt Real.pi_gt_three)
  exact ⟨⟨h₁.1,h₁.2.le⟩,⟨h₂.1,h₂.2.le⟩⟩

theorem same_copy (hx : ‖x-lattice k‖ ≤ 1) (hy : ‖y-lattice j‖ ≤ 1)
    (hxy : ‖x-y‖ ≤ 2) : k = j := by
  have h : ‖x-lattice j‖ ≤ 3 := by
    linarith only [norm_sub_le_norm_sub_add_norm_sub x y (lattice j),hxy,hy]
  exact (FlowTorus.unique_tile x).unique (mem_tile (by linarith)) (mem_tile h)

theorem copies_closed (hs : IsClosed S) (h : ∀ x ∈ S, ‖x‖ ≤ 1) :
    IsClosed (copies S) := by
  apply isClosed_of_closure_subset
  intro x hx
  obtain ⟨y,⟨k,hk⟩,hy⟩ := Metric.mem_closure_iff.mp hx 1 zero_lt_one
  refine ⟨k,?_⟩
  rw [← hs.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨z,⟨j,hj⟩,hz⟩ := Metric.mem_closure_iff.mp hx _ (lt_min zero_lt_one he)
  have hh : ‖y-z‖ ≤ 2 := by
    rw [← dist_eq_norm]
    linarith only [hy,(lt_min_iff.mp hz).1,dist_triangle y x z,dist_comm x y]
  have heq := same_copy (h _ hk) (h _ hj) hh
  subst j
  exact ⟨_,hj,by rw [dist_sub_right]; exact (lt_min_iff.mp hz).2⟩

theorem flow_sub (u : Regular T U) (q p : Icc 0 T) (x : Point) (k : Mode) :
    flow u q p (x-lattice k) = flow u q p x - lattice k := by
  apply eq_sub_iff_add_eq.mpr
  rw [← flow_lattice,sub_add_cancel]

theorem transported_copies (u : Regular T U) (q : Icc 0 T) (x : Point) :
    x ∈ transported u (copies S) q ↔ ∃ k, x-lattice k ∈ transported u S q := by
  simp only [transported_mem,copies,mem_ofPred_eq,flow_sub]

theorem periodic_deriv (h : Periodic V) (k : Mode) (x : Point) :
    fderiv ℝ V x = fderiv ℝ V (x-lattice k) := by
  have hp : (fun y => V (y+lattice k)) = V := funext fun y => h y k
  have ht := fderiv_comp_add_right (𝕜 := ℝ) (f := V) (x := x-lattice k) (lattice k)
  rw [hp,sub_add_cancel] at ht
  exact ht.symm

theorem periodic_jet (h : Periodic V) (k : Mode) (x : Point) (r : ℕ) :
    iteratedFDeriv ℝ r V x = iteratedFDeriv ℝ r V (x-lattice k) := by
  have hp : (fun y => V (y+lattice k)) = V := funext fun y => h y k
  have ht := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := V) r (lattice k) (x-lattice k)
  rw [hp,sub_add_cancel] at ht
  exact ht.symm

theorem short_chord (u : Regular T U) (hconv : ∀ p : Icc 0 T, Convex ℝ (P p))
    (hs : ∀ p : Icc 0 T, transported u S p ⊆ P p)
    (hsize : ∀ p : Icc 0 T, ∀ x ∈ transported u S p, ‖x‖ ≤ 1)
    (q : Icc 0 T) (hx : x ∈ transported u (copies S) q)
    (hy : y ∈ transported u (copies S) q) (hxy : ‖x-y‖ ≤ 2) :
    ∃ k, ∀ p : Icc 0 T, ∀ z ∈ segment ℝ (flow u q p x) (flow u q p y),
      z-lattice k ∈ P p := by
  obtain ⟨k,hk⟩ := (transported_copies u q x).mp hx
  obtain ⟨j,hj⟩ := (transported_copies u q y).mp hy
  have h := same_copy (hsize q _ hk) (hsize q _ hj) hxy
  subst j
  refine ⟨k,fun p z hz => ?_⟩
  have hx' := hs p ((transported_flow u S q p _).mpr hk)
  have hy' := hs p ((transported_flow u S q p _).mpr hj)
  rw [flow_sub,sub_eq_neg_add] at hx' hy'
  rw [sub_eq_neg_add]
  exact (hconv p).segment_subset hx' hy' ((mem_segment_translate ℝ _).mpr hz)

end GsqgSingular.OldField
end
