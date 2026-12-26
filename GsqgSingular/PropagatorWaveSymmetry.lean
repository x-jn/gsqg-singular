module

public import GsqgSingular.PropagatorWave

@[expose] public section

/-! # Pointwise representative and reflection on the closed bands -/

noncomputable section
namespace GsqgSingular.Propagator.StripProfile

open Set MeasureTheory Filter Horizontal Horizontal.VerticalJet
open Band (density both)
open Hyperplane (FullGraph both_pair)
open scoped ComplexConjugate

variable {α ε : ℝ} {φ : ℝ → ℝ} {M : ℕ} (w : StripProfile α ε φ)
    {u : Jet (domain ε) M}

theorem embed_eqOn {f : ℝ → ℂ} (hf : ContinuousOn f (domain ε))
    (he : (w.embed M u : ℝ → ℂ) =ᵐ[both (density φ)] f) :
    EqOn (value 0 u) f (domain ε) :=
  GraphKernel.signed_eqOn w.bump w.width w.thin ((w.embed_ae u).symm.trans he)
    (continuousOn_rep _ _) hf

theorem embed_reflection {X : FullGraph (density φ)} (he : w.embed M u = X)
    (hx : ∀ᵐ z ∂both (density φ), X (-z) = -conj (X z)) :
    ∀ z ∈ domain ε, value 0 u (-z) = -conj (value 0 u z) := by
  subst X
  have hu := w.embed_ae u
  have hu' : ∀ᵐ z ∂both (density φ), w.embed M u (-z) = value 0 u (-z) := by
    apply both_pair.mpr
    filter_upwards [both_pair.mp hu] with z hz
    exact ⟨hz.2,by rw [neg_neg]; exact hz.1⟩
  have hr : (fun z => value 0 u (-z)) =ᵐ[both (density φ)]
      fun z => -conj (value 0 u z) := by
    filter_upwards [hu,hu',hx] with z hz hz' hs
    exact hz'.symm.trans (hs.trans (congrArg (fun v => -conj v) hz))
  have hc : ContinuousOn (value 0 u) (domain ε) := continuousOn_rep _ _
  have hm : MapsTo (fun z => -z) (domain ε) (domain ε) := by
    intro y hy
    rcases hy with hy|hy
    · exact Or.inr ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
    · exact Or.inl ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
  exact fun _ hz => GraphKernel.signed_eqOn w.bump w.width w.thin hr
    (hc.comp continuousOn_id.neg hm) (Complex.continuous_conj.comp_continuousOn hc).neg hz

end GsqgSingular.Propagator.StripProfile
