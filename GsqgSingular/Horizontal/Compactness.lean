/- Adapted from Jianuo Xu, https://github.com/x-jn/gsqg-blowup, Gsqg/Compactness.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0.
   https://creativecommons.org/licenses/by/4.0/
   Imports and namespace changed for the present strip construction. -/
module

public import GsqgSingular.Spec
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section

/-!
# Closure of the vertical derivative equations
Only the graph argument on compact convex pieces is needed for the strip.
-/

noncomputable section
open Set Filter Metric
open scoped Topology

namespace GsqgSingular.Horizontal.Compactness

section Graph
variable {E F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P] {s : Set E}

/-- A total representative used only in derivatives within the closed set. -/
def rep (f : C(s,F)) (x : E) : F := by
  classical
  exact if h : x ∈ s then f ⟨x,h⟩ else 0

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
@[simp] theorem rep_of_mem (f : C(s,F)) {x : E} (hx : x ∈ s) :
    rep f x = f ⟨x,hx⟩ := by simp [rep, hx]

/-- The graph of differentiation within a compact convex domain is closed for
uniform convergence of functions and derivatives. Only a mean value estimate on
the intersection with a ball is needed, so no extension operator is used. -/
theorem closed_derivative_graph [CompactSpace s] (hs : Convex ℝ s)
    {f : P → C(s,F)} {d : P → C(s, E →L[ℝ] F)} (hf : Continuous f) (hd : Continuous d) :
    IsClosed {p | ∀ x ∈ s, HasFDerivWithinAt (rep (f p)) (rep (d p) x) s x} := by
  apply isClosed_of_closure_subset
  intro p hp x hx
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp
    ((d p).continuous.continuousAt (x := ⟨x,hx⟩)) ε hε
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hδ)]
    with y hy hyδ
  let A : Set P := {q |
    ‖f q ⟨y,hy⟩ - f q ⟨x,hx⟩ - rep (d p) x (y-x)‖ ≤ (dist (d q) (d p) + ε) * ‖y-x‖}
  have hclosed : IsClosed A :=
    isClosed_le (((((hf.eval_const ⟨y,hy⟩).sub (hf.eval_const ⟨x,hx⟩)).sub
      continuous_const)).norm) (((hd.dist continuous_const).add continuous_const).mul continuous_const)
  have hsub : {q | ∀ z ∈ s, HasFDerivWithinAt (rep (f q)) (rep (d q) z) s z} ⊆ A := by
    intro q hq
    have hD : ∀ z ∈ s ∩ ball x δ, HasFDerivWithinAt (rep (f q))
        (rep (d q) z) (s ∩ ball x δ) z :=
      fun z hz => (hq z hz.1).mono inter_subset_left
    have hb : ∀ z ∈ s ∩ ball x δ,
        ‖rep (d q) z - rep (d p) x‖ ≤ dist (d q) (d p) + ε := by
      intro z hz
      rw [← dist_eq_norm, rep_of_mem _ hz.1, rep_of_mem _ hx]
      refine (dist_triangle _ (d p ⟨z,hz.1⟩) _).trans (add_le_add
        (ContinuousMap.dist_apply_le_dist _) ?_)
      exact (hcont (x := ⟨z,hz.1⟩) hz.2).le
    have he := (hs.inter (convex_ball x δ)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      hD hb ⟨hx, mem_ball_self hδ⟩ ⟨hy, hyδ⟩
    rw [rep_of_mem _ hy, rep_of_mem _ hx] at he
    exact he
  have h := closure_minimal hsub hclosed hp
  change ‖_ - _ - _‖ ≤ (dist (d p) (d p) + ε) * ‖y-x‖ at h
  rw [dist_self, zero_add] at h
  rw [rep_of_mem _ hy, rep_of_mem _ hx]
  exact h

end Graph
end GsqgSingular.Horizontal.Compactness
