module

public import GsqgSingular.HyperplanePrincipalGraph
public import GsqgSingular.BandSmooth

@[expose] public section

/-!
# The normalized growing graph and its moving principal wave

Fix the upper-strip phase of the frozen mode before constructing
any moving solution. Its negative gives the displacement used at
order one. Both lower and upper bounds for its energy norm are
uniform in the large parameter.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open MeasureTheory Set Filter
open scoped ComplexConjugate RealInnerProductSpace
open Band (Scales Profile Space both density SmoothWave JetBound Bump)
open FirstScale (duration)

variable {q R ε k μ l c c₀ : ℝ} {φ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]

theorem normalized_norm (h : Bump ε φ) (hc : 0 < c) {f : ℝ → ℂ}
    (hw : SmoothWave ε φ q k μ f) (hf : ∀ u ∈ Band.I ε, c ≤ (f u).re)
    {g : FullGraph (density φ)} (hg : (g : ℝ → ℂ) =ᵐ[both (density φ)] -f) :
    Real.sqrt 2 * c ≤ ‖g‖ ∧ ‖g‖ ≤ Real.sqrt 2 := by
  have hb : ∀ᵐ u ∂density φ, 2 * c ^ 2 ≤ squarePair g u ∧ squarePair g u ≤ 2 := by
    filter_upwards [h.profile.strip,both_pair.mp hg] with u hu he
    have hp := (hf u hu).trans (Complex.re_le_norm _)
    have hl := pow_le_pow_left₀ hc.le hp 2
    have ht := pow_le_pow_left₀ (norm_nonneg _) (hw.upper u (Or.inr hu)) 2
    rw [squarePair,he.1,he.2,Pi.neg_apply,Pi.neg_apply,norm_neg,norm_neg,
      hw.symmetry u (Or.inr hu),norm_neg,Complex.norm_conj]
    constructor <;> linarith only [hl,ht]
  obtain ⟨hi,he⟩ := squarePair_integral g
  have hlow := integral_mono_ae (integrable_const (2 * c ^ 2)) hi
    (hb.mono fun _ hu => hu.1)
  have hhigh := integral_mono_ae hi (integrable_const (2:ℝ))
    (hb.mono fun _ hu => hu.2)
  rw [he] at hlow hhigh
  constructor
  · apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    simpa using hlow
  · apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    simpa using hhigh

omit [IsProbabilityMeasure (density φ)] in
theorem negative_graph (s : Scales q R ε) (h : Bump ε φ)
    {x y : Space (density φ)} {f : ℝ → ℂ} {d : ℝ}
    (he : f =ᵐ[both (density φ)] d • Band.parity x y) :
    (graphMap s h.profile ((-d) • growing x y) : ℝ → ℂ) =ᵐ[both (density φ)] -f := by
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul (-d) (graphMap s h.profile (growing x y)),
    graphMap_ae s h.profile (growing x y),he] with u h₁ h₂ hu
  rw [h₁,Pi.smul_apply,h₂,Pi.neg_apply,hu,Pi.smul_apply,neg_smul]
  rfl

/-- The mode, its sign and its representative are chosen independently
of the exterior parameters in the time change. -/
theorem normalized_moving_wave (s : Scales q R ε) (h : Bump ε φ)
    (E : ℝ) (hc : c₀ ∈ Ioc (0:ℝ) 1) :
    ∃ c > 0, ∃ C : ℕ → ℝ, ∀ᶠ L : ℝ in atTop,
    ∃ (l : ℝ) (x y : Space (density φ)) (z : ℝ) (f : ℝ → ℂ),
      let g := graphMap s h.profile (z • growing x y)
      Tuned (density φ) q R (scaleMu L) l ∧ ⟪Band.e (density φ),x⟫ = 1 ∧
      Band.Mode (density φ) q l 0 (scaleMu L) x y ∧
      Band.sigma (density φ) q l 0 = l * scaleMu L ∧
      z < 0 ∧ SmoothWave ε φ q l (scaleMu L) f ∧
      (∀ u ∈ Band.I ε, c ≤ (f u).re) ∧ (∀ m, JetBound ε f m (C m)) ∧
      ((g : ℝ → ℂ) =ᵐ[both (density φ)] -f) ∧
      Real.sqrt 2 * c ≤ ‖g‖ ∧ ‖g‖ ≤ Real.sqrt 2 ∧
      ∀ {a : ℝ} {lam B : ℝ → ℝ}
        (v : TimeChange.Evolution a (scaleQ L) (duration c₀ l L) l E lam B),
      let w := clockSchedule v (scaleQ_pos L)
      let r₀ := (L ^ 78)⁻¹
      let Y := modeTerminal x y
      let P := principalProjection x y
      ∃ X : ℝ → FullGraph (density φ),
        w.GraphPrincipal s h.profile zero_le_one P Y g r₀ X ∧
        (∀ U, w.GraphPrincipal s h.profile zero_le_one P Y g r₀ U → EqOn U X (Icc a 0)) ∧
        (∀ r, ∀ᵐ u ∂both (density φ), X r (-u) = -conj (X r u)) ∧
        WaveBounds a (-2 * duration c₀ l L) (-duration c₀ l L) (scaleQ L)
          (scaleQ L ^ (30*⌈E⌉₊+200)) (radius (l*scaleMu L) r₀) g X := by
  obtain ⟨c,hc',C,hC⟩ := Band.smooth_high_line s h
  refine ⟨c,hc',C,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),moving_wave s h.profile E hc] with L hL hW
  obtain ⟨l,x,y,v,hx,hm,hσ,hv⟩ := hW
  obtain ⟨f,d,hd,he,hw,hf,hj⟩ := hC l (scaleMu L) x y v.lower v.small.1 hx hm
  have hg := negative_graph s h he
  obtain ⟨hlo,hhi⟩ := normalized_norm h hc' hw hf hg
  refine ⟨l,x,y,-d,f,?_⟩
  intro g
  refine ⟨v,hx,hm,hσ,neg_lt_zero.mpr hd,hw,hf,hj,hg,hlo,hhi,?_⟩
  intro a lam B htime w r₀ Y P
  have ha : a ≤ 0 := by
    linarith only [htime.start,(scale_duration (v.pos s h.profile) hL hc).1]
  obtain ⟨hX,_,hB⟩ := hv htime (-d)
  obtain ⟨hp,hu,hr⟩ := principal_graph s h.profile (w := w) ha (v.pos s h.profile)
    v.small.1 hx hm hX
  exact ⟨_,hp,hu,hr,hB.graph s h.profile⟩

end GsqgSingular.Hyperplane
