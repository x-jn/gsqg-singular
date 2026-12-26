module

public import GsqgSingular.PropagatorEmbedding

@[expose] public section

/-! # Compatibility of the graph lifts at different orders

The L² equivalence class fixes the smooth representative on both
closed intervals, including all four endpoints. We use the canonical
zero extension only to state derivatives within the domain.
-/

noncomputable section
namespace GsqgSingular.Propagator.StripProfile

open Set MeasureTheory Filter Horizontal Horizontal.VerticalJet
open scoped ContDiff
open Band (density both)
open Hyperplane (FullGraph)

variable {α ε : ℝ} {φ : ℝ → ℝ} {M n : ℕ} (w : StripProfile α ε φ)
    {u : Jet (domain ε) M} {v : Jet (domain ε) n} {X : FullGraph (density φ)}

theorem embed_value_eq (h : w.embed M u = w.embed n v) : value 0 u = value 0 v := by
  have he : value 0 u =ᵐ[both (density φ)] value 0 v := by
    have hu := w.embed_ae u
    rw [h] at hu
    exact hu.symm.trans (w.embed_ae v)
  have hr := GraphKernel.signed_eqOn w.bump w.width w.thin he
    (continuousOn_rep _ _) (continuousOn_rep _ _)
  funext z
  by_cases hz : z ∈ domain ε
  · exact hr hz
  · simp [value,Compactness.rep,hz]

theorem embed_derivative_zero (h : 0+n ≤ M) (u : Jet (domain ε) M) :
    w.embed n (derivativeCLM (domain ε) M h u) = w.embed M u := by
  apply Lp.ext
  have he : value 0 (derivativeCLM (domain ε) M h u) = value 0 u := by
    rw [value,value,component_eq _ _ (Nat.zero_le n),component_eq _ _ (Nat.zero_le M),
      coord_derivativeCLM]
    rfl
  have hu := w.embed_ae (derivativeCLM (domain ε) M h u)
  rw [he] at hu
  exact hu.trans (w.embed_ae u).symm

theorem compatible (h : 0+n ≤ M) (he : w.embed M u = w.embed n v) :
    derivativeCLM (domain ε) M h u = v := by
  apply w.embed_injective n
  rw [w.embed_derivative_zero h,he]

include w in
theorem value_contDiffOn (u : Jet (domain ε) M) :
    ContDiffOn ℝ M (value 0 u) (domain ε) := by
  obtain ⟨hl,hd⟩ := domain_geometry w.width w.thin
  rw [value,component_eq _ _ (Nat.zero_le M)]
  exact contDiffOn_rep _ M hl hd u

include w in
theorem value_derivative (u : Jet (domain ε) M) (h : n ≤ M) :
    EqOn (iteratedDerivWithin n (value 0 u) (domain ε)) (value n u) (domain ε) := by
  obtain ⟨hl,hd⟩ := domain_geometry w.width w.thin
  rw [value,component_eq _ _ (Nat.zero_le M)]
  exact component_eq_deriv _ M hl hd u h

/-- Lifts of all finite orders of the same Hilbert-space element. -/
def SmoothGraph (X : FullGraph (density φ)) : Prop :=
  ∀ m : ℕ, ∃ x : Jet (domain ε) m, w.embed m x = X

theorem smoothGraph_iff : w.SmoothGraph X ↔
    ∃ f : ℝ → ℂ, ContDiffOn ℝ ∞ f (domain ε) ∧ X =ᵐ[both (density φ)] f := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := h 0
    refine ⟨value 0 u,contDiffOn_infty.mpr ?_,?_⟩
    · intro m
      obtain ⟨v,hv⟩ := h m
      rw [w.embed_value_eq (hu.trans hv.symm)]
      exact w.value_contDiffOn v
    · rw [← hu]
      exact w.embed_ae u
  · rintro ⟨f,hf,hX⟩ m
    obtain ⟨u,hu,_⟩ := (domain_iff_unique_jet m w.width w.thin f).mp
      (contDiffOn_infty.mp hf m)
    refine ⟨u,Lp.ext ((w.embed_ae u).trans ?_)⟩
    filter_upwards [w.ae_domain,hX] with z hz he
    rw [he,value,Compactness.rep_of_mem _ hz,component_eq _ _ (Nat.zero_le m)]
    exact hu ⟨z,hz⟩

theorem smooth_value (hu : w.embed M u = X) (h : w.SmoothGraph X) :
    ContDiffOn ℝ ∞ (value 0 u) (domain ε) := by
  apply contDiffOn_infty.mpr
  intro m
  obtain ⟨v,hv⟩ := h m
  rw [w.embed_value_eq (hu.trans hv.symm)]
  exact w.value_contDiffOn v

end GsqgSingular.Propagator.StripProfile
