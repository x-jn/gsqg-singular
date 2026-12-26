/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierUniformChoice
public import GsqgSingular.CarrierPrincipalMotion
public import GsqgSingular.PropagatorWaveSymmetry
public import GsqgSingular.FirstProfileBasis

@[expose] public section

/-!
# Joint selection of the nonlinear carrier and the principal trajectory

The common frozen jet is chosen before the exterior motion. Its norm
bound is the bound for the normalized frozen line, so both constants
precede the exponent of the moving clock. The continuous jet trajectory
works simultaneously for all choices of the two weight exponents.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
namespace GsqgSingular.Carrier.Principal
open Set Filter MeasureTheory Horizontal.VerticalJet
open Horizontal (value value_smul)
open LateGraph Propagator Hyperplane
open StripProfile (waveDegree)
open FirstScale (duration)
open Band (Scales density both JetBound SmoothWave)
open PacketBudget (coefficientData)
open scoped ComplexConjugate RealInnerProductSpace

variable {α ε R μ l L M E z c₀ : ℝ} {m p : ℕ} {φ : ℝ → ℝ}
    (w : StripProfile α ε φ) (s : Scales (α-1) R ε)
    {Z : Coeff} {f : ℝ → ℂ} {u : Jet (domain ε) m}

theorem normalize_jet (h : Solution α ε l μ φ f p Z)
    (hf : SmoothWave ε φ (α-1) l μ f) (hj : JetBound ε f m M)
    (hu : (w.embed m u : ℝ → ℂ) =ᵐ[both (density φ)] -f) :
    value 0 u = Z 1 1 ∧ ‖u‖ ≤ M := by
  have hv := w.embed_eqOn hf.smooth.continuous.neg.continuousOn hu
  obtain ⟨v,hv',he⟩ := hj
  constructor

  · rw [h.first,seed,ite_eq_left rfl]
    funext y
    by_cases hy : y ∈ domain ε
    · rw [Pi.neg_apply, cut_inside hy, hv hy]
      rfl
    · simp [value_outside _ hy, cut_outside hy]
  have hneg : u = (-1:ℂ) • v := by
    apply coord_zero_injective _ m (domain_geometry w.width w.thin).1
      (domain_geometry w.width w.thin).2
    refine ContinuousMap.ext fun y => ?_
    rw [← value_inside _ y.property, ← value_inside _ y.property, value_smul,
      Pi.smul_apply, he y.property, hv y.property, Pi.neg_apply, neg_one_smul]
  simpa only [hneg,norm_smul,norm_neg,norm_one,one_mul] using hv'

/-- The trajectory and its rate are measured on the same time interval. -/
def Lifted (A : Motion L E) (u : Jet (domain ε) m) (X : ℝ → FullGraph (density φ)) : Prop :=
    ∃ U : C(Icc A.s (0:ℝ), Jet (domain ε) m),
      (∀ t, w.embed m (U t) = X t) ∧
      (∀ t, ∀ y ∈ domain ε, value 0 (U t) (-y) = -conj (value 0 (U t) y)) ∧

      (∀ t, ∀ y ∈ domain ε, value 0 (rate w A.scalePath A.shearPath U t) (-y) =
        -conj (value 0 (rate w A.scalePath A.shearPath U t) y)) ∧
      (∀ t : Icc A.s (0:ℝ), (t:ℝ) ≤ -2 * duration A.c₀ A.f L →
        ‖U t‖ ≤ scaleQ L ^ waveDegree α m ⌈E⌉₊ *
          Hyperplane.radius (A.f * scaleMu L) ((L^78)⁻¹) (-2 * duration A.c₀ A.f L)) ∧
      ∀ b c : ℕ, InTime (A.clock α b c) (waveDegree α m ⌈E⌉₊) u U ∧
        (A.clock α b c).TimeDeriv U (rate w A.scalePath A.shearPath U)

theorem assemble (A : Motion L E)
    {Y : ℝ → Jet (domain ε) m} {X : ℝ → FullGraph (density φ)}
    (hY : Propagator.Solves (w.jetField A.schedule m 1) 0 A.s 0 A.s (Y A.s) Y)
    (he : ∀ r ∈ Icc A.s 0, w.embed m (Y r) = X r)
    (href : ∀ r, ∀ᵐ y ∂both (density φ), X r (-y) = -conj (X r y))
    (hb : StripProfile.WaveJetBounds A.s (-2 * duration A.c₀ A.f L) (-duration A.c₀ A.f L)
      (scaleQ L) (waveDegree α m ⌈E⌉₊)
      (Hyperplane.radius (A.f * scaleMu L) ((L^78)⁻¹)) u Y) :
    Lifted w A u X := by
  let U := WeightedStep.curve hY.continuousOn
  have hr (t : Icc A.s (0:ℝ)) : ∀ y ∈ domain ε, value 0 (U t) (-y) =
      -conj (value 0 (U t) y) := w.embed_reflection (he t t.property) (href t)
  exact ⟨U,fun t => he t t.property,hr,
    reflected_rate (A.clock α 0 0) A.negative (moving_rate A 0 0 w hY) hr,
    fun t ht => hb.initial t ⟨t.property.1,ht⟩,
    fun b c => ⟨in_time A b c w hY hb, moving_rate A b c w hY⟩⟩


/-- Uniform choice before the parameters of the moving packet. -/
theorem selected :
    have _hprob := w.bump.probability
    ∃ d > 0, ∃ H : ℕ → ℝ,
    ∀ (m : ℕ) {p : ℕ} {B ρ : ℝ}, 1 ≤ p → 1 ≤ B → 0 ≤ ρ →
    ∀ (E : ℝ) {c₀ : ℝ}, c₀ ∈ Ioc (0:ℝ) 1 →
    ∃ (D : coefficientData) (C₂ C₁ CQ : ℕ → ℕ → ℝ),
      (∀ b, ∀ z ∈ pairs p, 0 ≤ D b z) ∧
      ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧
      2 * Real.exp R * 2^m ≤ scaleQ L ∧
      scaleQ L ^ waveDegree α m ⌈E⌉₊ ≤ Real.exp (c₀ * L) ∧
      ∃ (l : ℝ) (x y : Band.Space (density φ)) (z : ℝ) (f : ℝ → ℂ)
        (Z : Coeff) (u : Jet (domain ε) m),
        let g := graphMap s w.bump.profile (z • growing x y)
        WaveAt α ε R ρ B L R d φ w.bump p D C₂ C₁ CQ l f Z ∧
        Tuned (density φ) (α-1) R (scaleMu L) l ∧ ⟪Band.e (density φ),x⟫ = 1 ∧
        Band.Mode (density φ) (α-1) l 0 (scaleMu L) x y ∧
        z < 0 ∧ (∀ j, JetBound ε f j (H j)) ∧
        l ∈ Icc (FirstProfile.bottom α w.bump) (FirstProfile.threshold α w.bump) ∧
        value 0 u = Z 1 1 ∧ ‖u‖ ≤ H m ∧
        w.embed m u = g ∧ w.graphMatrix m (l,0) u = (l*scaleMu L) • u ∧
        Real.sqrt 2 * d ≤ ‖g‖ ∧ ‖g‖ ≤ Real.sqrt 2 ∧

        ∀ A : Motion L E, A.f = l → A.c₀ = c₀ →
        ∃ X : ℝ → FullGraph (density φ),
          A.schedule.GraphPrincipal s w.bump.profile zero_le_one
            (principalProjection x y) (modeTerminal x y) g ((L^78)⁻¹) X ∧
          (∀ V, A.schedule.GraphPrincipal s w.bump.profile zero_le_one
            (principalProjection x y) (modeTerminal x y) g ((L^78)⁻¹) V →
              EqOn V X (Icc A.s 0)) ∧ Lifted w A u X := by
  have hprob := w.bump.probability
  obtain ⟨d,hd,H,hW⟩ := uniform_matched_wave s w.bump
  refine ⟨d,hd,H,?_⟩
  intro m p B ρ hp hB hρ E c₀ hc
  obtain ⟨D,C₂,C₁,CQ,hD,hZ⟩ := hW hp hB hρ E hc
  obtain ⟨_,hj⟩ := w.principal_jet s m E hc
  refine ⟨D,C₂,C₁,CQ,hD,?_⟩
  filter_upwards [hZ,hj,pay_early (waveDegree α m ⌈E⌉₊) m R hc.1] with L hL hJ hp'
  obtain ⟨l,x,y,z,f,Z,h₁,hl,hx,hm,_,hz,_,_,hF,hg,_,hlo,hhi,hX⟩ := hL.2
  obtain ⟨u,hu,_,he,hY⟩ := hJ z hl hx hm hhi
  have hu' : (w.embed m u : ℝ → ℂ) =ᵐ[both (density φ)] -f := by
    rw [hu]
    exact hg
  have hs := h₁
  obtain ⟨_,_,_,_,_,_,hf,_,_,hS,_⟩ := hs
  obtain ⟨hr,hb⟩ := normalize_jet w hS hf (hF m) hu'

  refine ⟨hL.1,hp'.1,hp'.2,l,x,y,z,f,Z,u,h₁,hl,hx,hm,hz,hF,⟨hl.lower,hl.upper⟩,
    hr,hb,hu,he,hlo,hhi,?_⟩
  intro A h₁' hc'
  rw [← h₁', ← hc'] at hX hY
  obtain ⟨X,hp₀,hU,href,hb'⟩ := hX A.law
  obtain ⟨Y,hsol,hXY,hj'⟩ := hY A.law X hp₀.solution hp₀.line hb'
  exact ⟨X,hp₀,hU,assemble w A hsol hXY href hj'⟩

end GsqgSingular.Carrier.Principal
