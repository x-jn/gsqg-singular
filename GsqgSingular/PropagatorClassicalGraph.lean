module

public import GsqgSingular.PropagatorClassical
public import GsqgSingular.PropagatorSmooth

@[expose] public section

/-! # A single classical representative in every finite order

The representative at order zero is chosen once. Injectivity of the
embedding then identifies each higher order lift at every time.
-/

noncomputable section
namespace GsqgSingular.Propagator.StripProfile

open Set MeasureTheory Horizontal Horizontal.VerticalJet
open Band (Scales density both)
open Hyperplane (Schedule FullGraph)
open scoped ContDiff

variable {α ε R k a b d : ℝ} {φ : ℝ → ℝ}
    (w : StripProfile α ε φ) (S : Schedule a b d)
    {X : ℝ → FullGraph (density φ)} {F : ℝ → ℝ → ℂ}

structure ClassicalGraph (k : ℝ) (X : ℝ → FullGraph (density φ)) (F : ℝ → ℝ → ℂ) : Prop where
  representative : ∀ t ∈ Icc a b, X t =ᵐ[both (density φ)] F t
  regular : ∀ t ∈ Icc a b, ContDiffOn ℝ ∞ (F t) (domain ε)
  lift : ∀ m : ℕ, ∃ U : ℝ → Jet (domain ε) m,
    Solves (w.jetField S m k) 0 a b a (U a) U ∧
    ∀ t ∈ Icc a b, w.embed m (U t) = X t ∧ value 0 (U t) = F t
  row : ∀ t ∈ Icc a b, ∀ y ∈ domain ε, Integrable (GraphKernel.blockDensity
    α (S.lam t*k) y (fun z => signedProfile φ z * F t z))
  equation : ∀ t ∈ Icc a b, ∀ y ∈ domain ε,
    HasDerivWithinAt (fun r => F r y)
      (GraphKernel.generator α φ (S.lam t*k) (F t) y -
        Complex.I*((S.lam t*k:ℝ):ℂ)*((S.shear t*y:ℝ):ℂ)*F t y) (Icc a b) t

theorem ClassicalGraph.unique {F' : ℝ → ℝ → ℂ}
    (h : w.ClassicalGraph S k X F) (h' : w.ClassicalGraph S k X F') :
    EqOn F F' (Icc a b) := by
  obtain ⟨U,_,hu⟩ := h.lift 0
  obtain ⟨V,_,hv⟩ := h'.lift 0
  intro t ht
  exact (hu t ht).2.symm.trans
    ((w.embed_value_eq ((hu t ht).1.trans (hv t ht).1.symm)).trans (hv t ht).2)

theorem ClassicalGraph.identify {m : ℕ} {u : Jet (domain ε) m} {t : ℝ}
    (h : w.ClassicalGraph S k X F) (ht : t ∈ Icc a b) (hu : w.embed m u = X t) :
    value 0 u = F t := by
  obtain ⟨U,_,hv⟩ := h.lift 0
  exact (w.embed_value_eq (hu.trans (hv t ht).1.symm)).trans (hv t ht).2

variable [IsProbabilityMeasure (density φ)] (σ : Scales (α-1) R ε)

include σ in
theorem classical_homogeneous (hab : a ≤ b) (hk : 0 ≤ k)
    (hX : S.GraphSolution (α-1) k 0 a (X a) X) (hx : w.SmoothGraph (X a)) :
    ∃ F, w.ClassicalGraph S k X F := by
  have hl (m : ℕ) : ∃ U : ℝ → Jet (domain ε) m,
      Solves (w.jetField S m k) (jetForcing S k 0) a b a (U a) U ∧
      ∀ t ∈ Icc a b, w.embed m (U t) = X t := by
    obtain ⟨x,hx⟩ := hx m
    have hN : IntervalIntegrable (0 : ℝ → Jet (domain ε) m) volume a b := intervalIntegrable_const
    obtain ⟨U,hU,_,he⟩ := w.jet_ivp σ S hk hN (left_mem_Icc.mpr hab) x
    have hz : (fun _ : ℝ => w.embed m (0 : Jet (domain ε) m)) = 0 := by
      funext
      exact map_zero _
    refine ⟨U,⟨hU.1,rfl,hU.2.2⟩,fun t ht => he X ?_ ht⟩
    simp only [Pi.zero_apply,hz,hx]
    exact hX
  obtain ⟨U,hU,he⟩ := hl 0
  refine ⟨fun t => value 0 (U t),?_,?_,?_,?_,?_⟩
  · intro t ht
    rw [← he t ht]
    exact w.embed_ae (U t)
  · intro t ht
    exact w.smooth_value (he t ht) (w.smooth_homogeneous σ hab hk hX hx t ht)
  · intro m
    obtain ⟨V,hV,hv⟩ := hl m
    have hz : jetForcing S k (0 : ℝ → Jet (domain ε) m) = 0 := by
      funext
      simp [jetForcing]
    rw [hz] at hV
    exact ⟨V,hV,fun t ht => ⟨hv t ht,w.embed_value_eq ((hv t ht).trans (he t ht).symm)⟩⟩
  · intro t _ y hy
    exact w.row_integrable (S.lam t*k) (U t) hy
  · intro t ht y hy
    have hd := w.point_deriv S hU continuousOn_const (left_mem_Icc.mpr hab) ht ⟨y,hy⟩
    have hz : value 0 (0 : Jet (domain ε) 0) y = 0 := by
      rw [value,map_zero,rep_zero,Pi.zero_apply]
    simpa only [Pi.zero_apply,hz,mul_zero,add_zero] using hd

end GsqgSingular.Propagator.StripProfile
