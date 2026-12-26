/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelBounds

@[expose] public section

/-!
# Uniform spatial derivative estimates in (nl:level)

All physical graphs with a given jet bound are estimated together.
The horizontal scale has already been applied in the graph coordinates.
-/

noncomputable section

namespace GsqgSingular.GraphLevel.Estimates

open Set MeasureTheory
open scoped ContDiff NNReal

variable {e a b B : ℝ} {n : ℕ} {p : ℝ → ℝ}

/-- Index the full class of physical graphs. No smallness of horizontal
derivatives, or bound on an additional derivative, occurs here. -/
structure Input (e : ℝ) (m : ℕ) (B : ℝ) where
  graph : Field
  bound : Bounded (domain e) m B graph
  vertical : ∀ x ∈ domain e,
    ‖fderivWithin ℝ graph (domain e) x (0,1)‖ ≤ 1/2

theorem data_of_input (he : 0 < e) (hab : a < b) (hs : Icc a b ⊆ bands e) (hB : 0 ≤ B) :
    Data (fun _ => 1) (n+1) a b
      (Input.graph (e := e) (m := n+1) (B := B)) Input.graph := by
  have hsub : strip a b ⊆ domain e := fun _ h => ⟨trivial,hs h.2⟩
  have hu : UniqueDiffOn ℝ (domain e) := uniqueDiffOn_univ.prod (unique_bands he)
  have h (i : Input e (n+1) B) := i.bound.mono hsub (unique_strip hab) hu
  have hr (i : Input e (n+1) B) : Regular a b i.graph := by
    refine ⟨hab,(h i).reg.of_le (by simp),?_⟩
    intro z hz
    rw [fderivWithin_subset hsub (unique_strip hab z hz)
      (i.bound.reg.differentiableOn (by simp) _ (hsub hz))]
    exact i.vertical _ (hsub hz)
  refine ⟨hab,hr,hr,fun i => (h i).reg,fun i => (h i).reg,?_⟩
  intro k hk
  refine ⟨B+B,add_nonneg hB hB,
    fun i z hz => ((h i).bound k hk z hz).trans (le_add_of_nonneg_right hB),
    fun i z hz => ((h i).bound k hk z hz).trans (le_add_of_nonneg_right hB),?_⟩
  intro i x y hx hy
  apply (dist_le_norm_add_norm _ _).trans
  exact (add_le_add ((h i).bound k hk x hx) ((h i).bound k hk y hy)).trans
    (le_mul_of_one_le_right (add_nonneg hB hB)
      (by simp))

/-- Uniform physical Cᵐ estimate, for m = n+1, over the entire family. -/
theorem spatial_bound (he : 0 < e) (he' : e ≤ 1/10) (n : ℕ) (hB : 0 ≤ B)
    (hp : ContDiff ℝ ∞ p)
    (hs : ∀ y, y ∉ interior (plus e) ∪ interior (minus e) → p y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Field, Bounded (domain e) (n+1) B f →
      (∀ x ∈ domain e, ‖fderivWithin ℝ f (domain e) x (0,1)‖ ≤ 1/2) →
      Bounded univ (n+1) C (scalar p f) := by
  have h₁ := data_of_input (n := n) he (a := 1-e) (b := 1+e)
    (by linarith) subset_union_left hB
  have h₂ := data_of_input (n := n) he (a := -1-e) (b := -1+e)
    (by linarith) subset_union_right hB
  obtain ⟨C,hC,h⟩ := (two_bands h₁ h₂ he' hp hs).difference uniqueDiffOn_univ
  exact ⟨C,hC,fun f hf hv => (h ⟨f,hf,hv⟩).1⟩

/-- Direct form for the profile W. The constant is fixed before any choice
of the graph, observation time or spatial scale. -/
theorem W_spatial_bound (he : 0 < e) (he' : e ≤ 1/10) (n : ℕ) (hB : 0 ≤ B)
    (hp : ContDiff ℝ ∞ p)
    (hs : ∀ y, y ∉ interior (plus e) ∪ interior (minus e) → p y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Z : Event → ℝ) (lam : ℝ → ℝ) (t : ℝ),
      let f := rescale Z t (lam t)
      Bounded (domain e) (n+1) B f →
      (∀ x ∈ domain e, ‖fderivWithin ℝ f (domain e) x (0,1)‖ ≤ 1/16) →
      ContDiff ℝ (n+1 : ℕ) (slice (W p lam Z) t) ∧
      ∀ k ≤ n+1, ∀ z, ‖iteratedFDeriv ℝ k (slice (W p lam Z) t) z‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := spatial_bound he he' n hB hp hs
  refine ⟨C,hC,?_⟩
  intro Z lam t f hf hv
  have hb : Bounded univ (n+1) C (slice (W p lam Z) t) :=
    h f hf (fun z hz => (hv z hz).trans (by norm_num))
  refine ⟨contDiffOn_univ.mp hb.reg,fun k hk z => ?_⟩
  simpa only [iteratedFDerivWithin_univ] using hb.bound k hk z (mem_univ z)

end GsqgSingular.GraphLevel.Estimates
