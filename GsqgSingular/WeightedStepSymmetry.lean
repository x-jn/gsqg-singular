/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepResponse
public import GsqgSingular.WeightedStepParity

@[expose] public section

/-!
# Pointwise symmetry of selected coefficients

The energy-space reflection identity is transferred to both closed
bands, including all endpoints, by bump positivity and continuity.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set MeasureTheory Propagator Hyperplane Horizontal Horizontal.VerticalJet
open Band (density Scales)
open scoped ComplexConjugate

variable {α ε R a k d : ℝ} {φ : ℝ → ℝ} {M : ℕ}
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)

def EvenPotential (N : Course ε M a) : Prop :=
  ∀ t, ∀ y ∈ domain ε, value 0 (N t) (-y) = conj (value 0 (N t) y)

def OddCoefficient (X : Course ε M a) : Prop :=
  ∀ t, ∀ y ∈ domain ε, value 0 (X t) (-y) = -conj (value 0 (X t) y)

theorem EvenPotential.bar {N : Course ε M a} (h : EvenPotential N) :
    EvenPotential (barPath N) := by
  intro t y hy
  rw [barPath_apply,value_bar,value_bar,h t y hy]

theorem OddCoefficient.bar {X : Course ε M a} (h : OddCoefficient X) :
    OddCoefficient (barPath X) := by
  intro t y hy
  rw [barPath_apply,value_bar,value_bar,h t y hy,map_neg]

theorem even_forcing {N : Course ε M a} (h : EvenPotential N) :
    ∀ r, OddGraph (Complex.I • w.embed M (extend N r)) := by
  intro r
  unfold OddGraph
  filter_upwards [both_pair.mp (Lp.coeFn_smul Complex.I (w.embed M (extend N r))),
      both_pair.mp (w.embed_ae (extend N r)),both_pair.mp w.ae_domain] with y hs he hy
  rw [hs.1,hs.2,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,he.1,he.2]
  by_cases hr : r ∈ Icc a 0
  · rw [extend_on _ hr,h _ _ hy.1,map_mul,Complex.conj_I,neg_mul,neg_neg]
  · have hz : extend N r = 0 := dite_eq_right hr
    simp [hz,value,Compactness.rep]

theorem odd_embed {x : Jet (domain ε) M} (h : OddGraph (w.embed M x)) :
    ∀ y ∈ domain ε, value 0 x (-y) = -conj (value 0 x y) := by
  have he : (fun y => value 0 x (-y)) =ᵐ[Band.both (density φ)]
      fun y => -conj (value 0 x y) := by
    apply both_pair.mpr
    unfold OddGraph at h
    filter_upwards [h,both_pair.mp (w.embed_ae x)] with z hz he
    rw [he.1,he.2] at hz
    exact ⟨hz,by simp only [neg_neg,hz,map_neg,starRingEnd_self_apply]⟩
  have hc : ContinuousOn (value 0 x) (domain ε) := continuousOn_rep _ _
  have hn : MapsTo (fun y => -y) (domain ε) (domain ε) := by
    intro y hy
    rcases hy with hy|hy
    · exact Or.inr ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
    · exact Or.inl ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
  have he' := GraphKernel.signed_eqOn w.bump w.width w.thin he
    (hc.comp continuous_neg.continuousOn hn)
    (Complex.continuous_conj.comp_continuousOn hc).neg
  exact fun _ hy => he' hy

variable [IsProbabilityMeasure (density φ)]
    {S : Schedule a 0 d} {X N : Course ε M a}

include σ in
theorem response_odd (ha : a ≤ 0) (hk : 0 ≤ k) (h : IsResponse w S k N X)
    (hN : EvenPotential N) (hz : OddGraph (w.embed M (extend X a))) :
    OddCoefficient X := by
  have hA := w.jetField_continuousOn S M k
  have hF := forcing_continuousOn S k N
  have hs := left_mem_Icc.mpr ha
  have he := solve_unique hA hF hs h rfl
  have hG := w.jet_solution σ S (solve_solves hA hF hs (extend X a))
  intro t
  have ht := odd_graph_solution σ w.bump.profile ha hk (even_forcing w hN) hG hz t t.property
  change OddGraph (w.embed M (solve hA hF a (extend X a) t)) at ht
  rw [← he t.property,extend_on X t.property] at ht
  exact odd_embed w ht

end GsqgSingular.WeightedStep
