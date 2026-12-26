module

public import GsqgSingular.PropagatorConstraint

@[expose] public section

/-! # Local choices of a normal in ev:cont

A local continuous choice of the terminal line is enough. Different
overlapping choices may be related by arbitrary nonzero, possibly
discontinuous, scalar factors. The prescribed bracket scales with the
normal, which leaves a zero bracket unchanged.
-/

noncomputable section
namespace GsqgSingular.Propagator.Constraint

open Set Filter MeasureTheory
open scoped Topology

variable {a b : ℝ} {E H Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : E →L[ℝ] H) (R : E →L[ℝ] E) (J : H →L[ℝ] H)

def rescale (c : ℝ) (p : Constraint a b E) : Constraint a b E :=
  ((p.1.1,p.1.2.1,p.1.2.2.1,c • p.1.2.2.2),p.2.1,c * p.2.2)

theorem path_rescale (p : Constraint a b E) (hne : ι (back p) ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    path ι R J (rescale c p) = path ι R J p := by
  ext t
  rw [path_apply,path_apply]
  exact congrFun (tracePath_smul (Data.generator_continuousOn p.1) (Data.source_integrable p.1)
    ι R J (s := p.1.2.2.1) (t := p.2.1) (y := p.1.2.2.2) hc hne p.2.2) t

variable [TopologicalSpace Z] {p q : Z → Constraint a b E} {x : Z}

theorem continuousAt_of_local (hq : ContinuousAt q x) (hne : ι (back (q x)) ≠ 0)
    (he : ∀ᶠ z in 𝓝 x, ∃ c : ℝ, c ≠ 0 ∧ p z = rescale c (q z)) :
    ContinuousAt (fun z => path ι R J (p z)) x := by
  have hb : ContinuousAt (fun z => ι (back (q z))) x :=
    ι.continuous.continuousAt.comp (continuous_back.continuousAt.comp hq)
  apply ((continuousAt_path ι R J (q x) hne).comp hq).congr
  filter_upwards [he,hb.eventually_ne hne] with z hz hv
  obtain ⟨c,hc,heq⟩ := hz
  rw [heq,path_rescale ι R J _ hv hc]
  rfl

/-- Relative continuity on a parameter space, for instance a
frequency region times a space of Bochner sources. -/
theorem continuous_of_local
    (h : ∀ x : Z, ∃ q : Z → Constraint a b E, ContinuousAt q x ∧ ι (back (q x)) ≠ 0 ∧
      ∀ᶠ z in 𝓝 x, ∃ c : ℝ, c ≠ 0 ∧ p z = rescale c (q z)) :
    Continuous (fun z => path ι R J (p z)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨q,hq,hne,he⟩ := h x
  exact continuousAt_of_local ι R J hq hne he

/-- The family of selected paths is strongly measurable even if the
global normalization of the terminal vectors is not measurable. -/
theorem stronglyMeasurable_of_local {Ω : Type*} [MeasurableSpace Ω] {u : Ω → Z}
    (hu : StronglyMeasurable u)
    (h : ∀ x : Z, ∃ q : Z → Constraint a b E, ContinuousAt q x ∧ ι (back (q x)) ≠ 0 ∧
      ∀ᶠ z in 𝓝 x, ∃ c : ℝ, c ≠ 0 ∧ p z = rescale c (q z)) :
    StronglyMeasurable (fun ω => path ι R J (p (u ω))) :=
  (continuous_of_local ι R J h).comp_stronglyMeasurable hu

end GsqgSingular.Propagator.Constraint
