module

public import GsqgSingular.PropagatorWaveSymmetry
public import GsqgSingular.HyperplaneNormalized

@[expose] public section

/-! # The principal wave with its chosen frozen normalization

The positive frozen mode f and its negative graph u are fixed before
the exterior field. The graph and the principal trajectory have
compatible closed-band representatives at the chosen order M.
-/

noncomputable section
namespace GsqgSingular.Propagator.StripProfile

open Set Filter MeasureTheory Horizontal Horizontal.VerticalJet
open Band (Scales Space density)
open Hyperplane (FullGraph Tuned graphMap growing modeTerminal principalProjection
  scaleQ scaleMu scaleQ_pos clockSchedule radius normalized_moving_wave)
open FirstScale (duration)
open scoped RealInnerProductSpace ComplexConjugate

variable {α ε R c₀ : ℝ} {φ : ℝ → ℝ}
    [IsProbabilityMeasure (density φ)] (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)

theorem ev_wave (M : ℕ) (E : ℝ) (hc : c₀ ∈ Ioc (0:ℝ) 1) :
    ∃ c > 0, ∃ G : ℝ, ∀ᶠ L : ℝ in atTop,
    ∃ (l : ℝ) (x y : Space (density φ)) (z : ℝ) (f : ℝ → ℂ)
        (u : Jet (domain ε) M),
      let g := graphMap σ w.bump.profile (z • growing x y)
      Tuned (density φ) (α-1) R (scaleMu L) l ∧ ⟪Band.e (density φ),x⟫ = 1 ∧
      Band.Mode (density φ) (α-1) l 0 (scaleMu L) x y ∧
      Band.sigma (density φ) (α-1) l 0 = l*scaleMu L ∧ z < 0 ∧
      Band.SmoothWave ε φ (α-1) l (scaleMu L) f ∧
      (∀ t ∈ Band.I ε, c ≤ (f t).re) ∧ EqOn (value 0 u) (-f) (domain ε) ∧
      w.embed M u = g ∧ ‖u‖ ≤ G ∧ w.graphMatrix M (l,0) u = (l*scaleMu L) • u ∧
      ∀ {a : ℝ} {lam B : ℝ → ℝ}
        (v : TimeChange.Evolution a (scaleQ L) (duration c₀ l L) l E lam B),
        let S := clockSchedule v (scaleQ_pos L)
        let T := duration c₀ l L
        let r₀ := (L^78)⁻¹
        let P := principalProjection x y
        let Z := modeTerminal x y
        ∃ (X : ℝ → FullGraph (density φ)) (Y : ℝ → Jet (domain ε) M),
          S.GraphPrincipal σ w.bump.profile zero_le_one P Z g r₀ X ∧
          (∀ U, S.GraphPrincipal σ w.bump.profile zero_le_one P Z g r₀ U →
            EqOn U X (Icc a 0)) ∧
          Solves (w.jetField S M 1) 0 a 0 a (Y a) Y ∧
          (∀ r ∈ Icc a 0, w.embed M (Y r) = X r) ∧
          (∀ r ∈ Icc a 0, ∀ t ∈ domain ε, value 0 (Y r) (-t) = -conj (value 0 (Y r) t)) ∧
          WaveJetBounds a (-2*T) (-T) (scaleQ L) (waveDegree α M ⌈E⌉₊)
            (radius (l*scaleMu L) r₀) u Y := by
  obtain ⟨c,hc',_,hf⟩ := normalized_moving_wave σ w.bump E hc
  obtain ⟨G,hg⟩ := w.principal_jet σ M E hc
  refine ⟨c,hc',G,?_⟩
  filter_upwards [hf,hg] with L hv hJ
  obtain ⟨l,x,y,z,f,hl,hx,hm,hσ,hz,hw,hc₀,_,hfg,_,hg',hX⟩ := hv
  obtain ⟨u,hu,hU,he,hY⟩ := hJ z hl hx hm hg'
  refine ⟨l,x,y,z,f,u,?_⟩
  intro g
  have hu' : (w.embed M u : ℝ → ℂ) =ᵐ[Band.both (density φ)] -f := by
    rw [hu]
    exact hfg
  refine ⟨hl,hx,hm,hσ,hz,hw,hc₀,w.embed_eqOn hw.smooth.continuous.neg.continuousOn hu',
    hu,hU,he,?_⟩
  intro a lam B v S T r₀ P Z
  obtain ⟨X,hp,huniq,href,hB⟩ := hX v
  obtain ⟨Y,hsol,hXY,hbound⟩ := hY v X hp.solution hp.line hB
  exact ⟨X,Y,hp,huniq,hsol,hXY,fun r hr => w.embed_reflection (hXY r hr) (href r),hbound⟩

end GsqgSingular.Propagator.StripProfile
