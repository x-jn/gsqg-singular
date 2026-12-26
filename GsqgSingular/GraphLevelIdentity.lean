/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelTransport
public import GsqgSingular.GraphLevelUniform

@[expose] public section

/-!
# The graph identity (nl:level)

The graph is evaluated at x = λ(t) X. The output uses GsqgSingular.Path
and the same one-sided derivative convention as GsqgSingular.Solves.
-/

noncomputable section

namespace GsqgSingular.GraphLevel

open Set MeasureTheory
open scoped ContDiff

variable {α e M : ℝ} {φ p lam : ℝ → ℝ} {I : Set ℝ} {Z : Event → ℝ}
  {K : ℝ → ℝ → ℝ}

/-- Spatial profile in time-first coordinates. -/
def scalarPath (p lam : ℝ → ℝ) (Z : Event → ℝ) : Path := slice (W p lam Z)

theorem Admissible.path_C1 (A : Admissible e I p Z) (hi : UniqueDiffOn ℝ I)
    (hl : ContDiffOn ℝ 1 lam I) :
    ContDiffOn ℝ 1 (Function.uncurry (scalarPath p lam Z)) (I ×ˢ (univ : Set Point)) :=
  (A.W_C1 hi hl).comp
    ((contDiffOn_fst.prodMk contDiffOn_snd.fst).prodMk contDiffOn_snd.snd)
    (fun _ h => ⟨⟨h.1,trivial⟩,trivial⟩)

theorem Admissible.scaled_vertical (A : Admissible e I p Z) {t : ℝ} (ht : t ∈ I)
    (l : ℝ) (z : Point) (hz : z ∈ Estimates.domain e) :
    ‖fderivWithin ℝ (Estimates.rescale Z t l) (Estimates.domain e) z (0,1)‖ ≤ 1/16 := by
  let Q (q : Point) := ((t,l*q.1),q.2)
  have hm : MapsTo Q (Estimates.domain e) (shape I (bands e)) :=
    fun _ h => ⟨⟨ht,trivial⟩,h.2⟩
  have d := hasFDerivWithinAt_id (𝕜 := ℝ) (s := Estimates.domain e) z
  have hd := (A.smooth.differentiableOn one_ne_zero _ (hm hz)).hasFDerivWithinAt.comp z
    (((hasFDerivAt_const t z).hasFDerivWithinAt.prodMk (d.fst.const_smul l)).prodMk d.snd) hm
  have hu : UniqueDiffOn ℝ (Estimates.domain e) := uniqueDiffOn_univ.prod (unique_bands A.positive)
  change ‖fderivWithin ℝ (Z ∘ Q) (Estimates.domain e) z (0,1)‖ ≤ _
  rw [hd.fderivWithin (hu z hz)]
  simpa [Q] using A.slope _ (hm hz)

/-- The physical Cᵐ bound is independent of time, horizontal extent and
frequency scale once the derivatives of the rescaled graph are bounded. -/
theorem spatial_estimate (h : Band.Bump e φ) (he : 0 < e) (he' : e ≤ 1/10)
    (n : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Set ℝ) (Z : Event → ℝ) (lam : ℝ → ℝ) (t : ℝ),
      Admissible e I (signedDensity φ) Z → t ∈ I →
      Estimates.Bounded (Estimates.domain e) (n+1) B (Estimates.rescale Z t (lam t)) →
      ContDiff ℝ (n+1 : ℕ) (scalarPath (signedDensity φ) lam Z t) ∧
      ∀ k ≤ n+1, ∀ z, ‖iteratedFDeriv ℝ k (scalarPath (signedDensity φ) lam Z t) z‖ ≤ C := by
  obtain ⟨C,hC,hf⟩ := Estimates.W_spatial_bound he he' n hB
    (signedDensity_smooth h) (signedDensity_support h)
  exact ⟨C,hC,fun _ Z lam t A ht hb => hf Z lam t hb (A.scaled_vertical ht (lam t))⟩

/-- Both admissible Green operators in (nl:level), with their physical
normalization. Only the cutoff assumptions needed by this lemma enter. -/
inductive GreenKernel (α : ℝ) : (ℝ → ℝ → ℝ) → Prop
  | full : GreenKernel α (GraphKernel.potential α (GraphKernel.greenConstant α))
  | cutoff (ρ : ℝ → ℝ) (d : ℝ) (hm : Measurable ρ) (hb : ∀ v, |ρ v| ≤ 1) :
      GreenKernel α (GraphKernel.cutoff ρ d α (GraphKernel.greenConstant α))

theorem GreenKernel.strip (h : GreenKernel α K) (ha : 1 < α) (hb : α < 2) :
    StripKernel K := by
  cases h with
  | full => exact full_kernel ha hb _
  | cutoff ρ d hm hρ => exact cutoff_kernel ha hb hm hρ _ _

/-- Pointwise conclusions and integrability statements. The graph equation
is needed only in the last assertion. -/
structure Identity (I : Set ℝ) (e : ℝ) (φ lam : ℝ → ℝ) (Z : Event → ℝ)
    (K : ℝ → ℝ → ℝ) (w : Path) : Prop where
  profile : ∀ t ∈ I, ∀ X Y, w t (X,Y) =
    ∫ y in bands e, {y | Y < y + Z ((t,lam t*X),y)}.indicator (signedDensity φ) y
  smooth : ContDiffOn ℝ 1 (Function.uncurry w) (I ×ˢ (univ : Set Point))
  range : ∀ t ∈ I, ∀ z, w t z ∈ Icc (0:ℝ) 1
  plateau : ∀ t ∈ I, ∀ z : Point, |z.2| ≤ 3/4 → w t z = 1
  exterior : ∀ t ∈ I, ∀ z : Point, 5/4 ≤ |z.2| → w t z = 0
  even : ∀ t ∈ I, (∀ x, ∀ y ∈ bands e, Z ((t,-x),-y) = -Z ((t,x),y)) →
    Function.Even (w t)
  on_graph : ∀ t ∈ I, ∀ X, ∀ y ∈ bands e, w t (X,y + Z ((t,lam t*X),y)) = Band.b φ y
  integrable : ∀ t ∈ I, ∀ z : Point, Integrable (fun q : Point => K q.1 q.2 * w t (z-q))
  graph_integrable : ∀ t ∈ I, ∀ z : Point, z.2 ∈ bands e →
    Integrable (fun q : Point => signedDensity φ q.2 *
      GraphKernel.primitive K q.1 (separation (lam t) (slice Z t) z q))
  restricted : ∀ t ∈ I, ∀ X, ∀ y ∈ bands e,
    potential K (w t) (X,y + Z ((t,lam t*X),y)) =
      graphPotential K (lam t) (signedDensity φ) (slice Z t) (lam t*X,y)
  potential_C1 : ∀ t ∈ I, ContDiff ℝ 1 (potential K (w t))
  velocity_eq : ∀ t ∈ I, ∀ z, velocity K (w t) z =
    ∫ q : Point, K q.1 q.2 • hamiltonian (fderiv ℝ (w t) (z-q))
  transport : ∀ t ∈ I, ∀ ν χ β, ∀ Ψ : Field, lam t ≠ 0 →
    HasDerivWithinAt lam (-2*χ*lam t) I t →
    GraphEquation I e K (signedDensity φ) lam Z t ν β Ψ →
    ∀ z : Point, ∀ dΨ : Point →L[ℝ] ℝ,
      (3/4 < |z.2| → |z.2| < 5/4 → HasFDerivAt Ψ dΨ z) →
      HasDerivWithinAt (fun r => w r z)
        (-(fderiv ℝ (w t) z (drift K (w t) ν χ β z dΨ))) I t

/-- Form with an arbitrary strip-integrable kernel. -/
theorem Admissible.identity (A : Admissible e I (signedDensity φ) Z)
    (h : Band.Bump e φ) (hi : UniqueDiffOn ℝ I)
    (hl : ContDiffOn ℝ 1 lam I) (hK : StripKernel K)
    (hm : 0 ≤ M) (hM : ∀ t ∈ I, HorizontalBound I e Z t M) :
    Identity I e φ lam Z K (scalarPath (signedDensity φ) lam Z) := by
  have hn := normalized h A.narrow
  exact {
    profile := fun t _ => A.profile_formula t
    smooth := A.path_C1 hi hl
    range := fun _ ht z => (A.W_bounds ht z.1 z.2 hn.upper hn.mass).1
    plateau := fun _ ht z => (A.W_bounds ht z.1 z.2 hn.upper hn.mass).2.1
    exterior := fun _ ht z => (A.W_bounds ht z.1 z.2 hn.upper hn.mass).2.2
    even := fun _ ht => A.slice_even hi ht
    on_graph := fun _ ht X _ hy => W_eq_b h A hi ht hy X
    integrable := fun _ ht => A.potential_integrable hi hl hn hK ht
    graph_integrable := fun t ht _ hz => A.graph_integrable hi hK ht (lam t) hz
    restricted := fun _ ht X _ hy => A.potential_on_graph hi hl hn hK ht hy X
    potential_C1 := fun t ht => (A.potential_C1 hi hl hn hK ht hm (hM t ht)).1
    velocity_eq := fun t ht => A.velocity_eq hi hl hn hK ht hm (hM t ht)
    transport := fun t ht _ _ _ _ hl0 hl' hlev =>
      A.transport hi hl hn hK ht hl0 hl' hm (hM t ht) hlev
  }

/-- Lemma (nl:level) for 1 < α < 2, at finite or infinite cutoff radius.
The estimates for higher spatial derivatives are in spatial_estimate. -/
theorem level (ha : 1 < α) (hb : α < 2) (hK : GreenKernel α K)
    (h : Band.Bump e φ) (he : 0 < e) (he' : e ≤ 1/10)
    (hi : UniqueDiffOn ℝ I) (hl : ContDiffOn ℝ 1 lam I)
    (hz : ContDiffOn ℝ 1 Z (shape I (bands e)))
    (hbnd : ∀ w ∈ shape I (bands e), |Z w| +
      ‖fderivWithin ℝ Z (shape I (bands e)) w ((0,0),1)‖ ≤ 1/16)
    (hm : 0 ≤ M) (hM : ∀ t ∈ I, HorizontalBound I e Z t M) :
    Identity I e φ lam Z K (scalarPath (signedDensity φ) lam Z) :=
  (admissible_of_bump h he he' hz hbnd).identity h hi hl (hK.strip ha hb) hm hM

end GsqgSingular.GraphLevel
