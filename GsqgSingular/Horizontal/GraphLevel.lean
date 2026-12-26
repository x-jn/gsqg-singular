/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.Synthesis
public import GsqgSingular.GraphLevel

@[expose] public section

/-!
# From the Fourier norm to the level-set hypotheses

The graph is identified with the real part of its horizontal synthesis
only on the bands. Given space-time regularity, the vertical component
of its differential is determined there, including all four endpoints.
-/

noncomputable section
open Set MeasureTheory
namespace GsqgSingular.Horizontal
open VerticalJet StarProduct GraphLevel

theorem bands_eq_domain (e : ℝ) : bands e = domain e := union_comm _ _

variable {e : ℝ} {m : ℕ} {I : Set ℝ} [CompactSpace I] {μ : Measure ℝ}
  {W : Weights I} {f : ℝ → C(I, Jet (domain e) m)} {Z : Event → ℝ}

theorem vertical_derivative (he : 0 < e) (he' : e ≤ 1/10) (hm : 1 ≤ m)
    (hz : ContDiffOn ℝ 1 Z (shape I (bands e)))
    (hr : ∀ t : I, ∀ x y : ℝ, y ∈ domain e →
      Z ((t,x),y) = (value 0 (synth μ f x t) y).re)
    (t : I) (x y : ℝ) (hy : y ∈ domain e) :
    fderivWithin ℝ Z (shape I (bands e)) ((t,x),y) ((0,0),1) =
      (value 1 (synth μ f x t) y).re := by
  rw [bands_eq_domain] at hz ⊢
  have hd := (hz.differentiableOn one_ne_zero ((t,x),y) ⟨⟨t.property,trivial⟩,hy⟩).hasFDerivWithinAt
  have h₁ : HasDerivWithinAt (fun r => Z ((t,x),r))
      (fderivWithin ℝ Z (shape I (domain e)) ((t,x),y) ((0,0),1)) (domain e) y :=
    hd.comp_hasDerivWithinAt (t := shape I (domain e)) y
      (((hasDerivAt_const y ((t.val,x) : ℝ × ℝ)).prodMk (hasDerivAt_id' y)).hasDerivWithinAt)
      (fun _ h => ⟨⟨t.property,trivial⟩,h⟩)
  obtain ⟨hl,hu⟩ := domain_geometry he he'
  have hv : HasDerivWithinAt (value 0 (synth μ f x t))
      (value 1 (synth μ f x t) y) (domain e) y :=
    deriv_component _ _ hl _ (show 0 < m from hm) hy
  have h₂ : HasDerivWithinAt (fun r => Z ((t,x),r))
      (value 1 (synth μ f x t) y).re (domain e) y :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt _ hv).congr_of_mem (hr t x) hy
  exact (h₁.derivWithin (hu y hy)).symm.trans (h₂.derivWithin (hu y hy))

/-- The smallness and slope restrictions follow from a single bound
on the total-order Fourier mass. Time smoothness enters separately. -/
theorem admissible_of_mass (he : 0 < e) (he' : e ≤ 1/10) (hm : 1 ≤ m)
    {p : ℝ → ℝ} (hp : Continuous p) (ho : ∀ y, p (-y) = -p y)
    (hs : ∀ y, y ∉ interior (plus e) ∪ interior (minus e) → p y = 0)
    (hz : ContDiffOn ℝ 1 Z (shape I (bands e)))
    (hf : W.Finite μ f) (hb : ∀ t : I, W.w t * (W.mass μ f).toReal ≤ 1/16)
    (hr : ∀ t : I, ∀ x y : ℝ, y ∈ domain e →
      Z ((t,x),y) = (value 0 (synth μ f x t) y).re) :
    Admissible e I p Z := by
  refine ⟨he, he', hp, ho, hs, hz, ?_, ?_⟩
  · rintro ⟨⟨t,x⟩,y⟩ hw
    have hy : y ∈ domain e := bands_eq_domain e ▸ (show y ∈ bands e from hw.2)
    let s : I := ⟨t,hw.1.1⟩
    rw [hr s x y hy]
    exact (Complex.abs_re_le_norm _).trans ((hf.value_le s x y 0).trans (hb s))
  · rintro ⟨⟨t,x⟩,y⟩ hw
    have hy : y ∈ domain e := bands_eq_domain e ▸ (show y ∈ bands e from hw.2)
    let s : I := ⟨t,hw.1.1⟩
    rw [vertical_derivative he he' hm hz hr s x y hy, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans ((hf.value_le s x y 1).trans (hb s))

end GsqgSingular.Horizontal
