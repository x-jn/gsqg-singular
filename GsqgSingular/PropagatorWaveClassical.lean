module

public import GsqgSingular.PropagatorWaveNormalized
public import GsqgSingular.PropagatorClassicalGraph
public import GsqgSingular.PropagatorPrincipalLift

@[expose] public section

/-! # Principal wave with order-independent representatives

The frozen normalization and the moving graph are chosen before
the order of differentiation. The uniform thresholds for the bounds
may depend on that order. The estimates use Band.JetBound, the sum
of the vertical derivative suprema on the two closed bands.
-/

noncomputable section
namespace GsqgSingular.Propagator.StripProfile

open Set Filter MeasureTheory Horizontal Horizontal.VerticalJet
open Band (Scales Space density both JetBound)
open Hyperplane (FullGraph Tuned graphMap growing modeTerminal principalProjection
  scaleQ scaleMu scaleQ_pos clockSchedule radius normalized_moving_wave scale_duration
  principal_choice WaveBounds)
open FirstScale (duration)
open scoped RealInnerProductSpace ComplexConjugate

variable {α ε R c₀ : ℝ} {φ : ℝ → ℝ}
    [IsProbabilityMeasure (density φ)]
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)

theorem wave_classical (E : ℝ) (hc : c₀ ∈ Ioc (0:ℝ) 1) :
    ∃ c > 0, ∃ C : ℕ → ℝ, ∀ᶠ L : ℝ in atTop,
    ∃ (l : ℝ) (x y : Space (density φ)) (z : ℝ) (f : ℝ → ℂ),
      let g := graphMap σ w.bump.profile (z • growing x y)
      Tuned (density φ) (α-1) R (scaleMu L) l ∧ ⟪Band.e (density φ),x⟫ = 1 ∧
      Band.Mode (density φ) (α-1) l 0 (scaleMu L) x y ∧
      Band.sigma (density φ) (α-1) l 0 = l*scaleMu L ∧ z < 0 ∧
      Band.SmoothWave ε φ (α-1) l (scaleMu L) f ∧
      (∀ t ∈ Band.I ε, c ≤ (f t).re) ∧ (∀ m, JetBound ε f m (C m)) ∧
      ((g : ℝ → ℂ) =ᵐ[both (density φ)] -f) ∧
      Real.sqrt 2*c ≤ ‖g‖ ∧ ‖g‖ ≤ Real.sqrt 2 ∧
      ∀ {a : ℝ} {lam B : ℝ → ℝ}
        (v : TimeChange.Evolution a (scaleQ L) (duration c₀ l L) l E lam B),
        let S := clockSchedule v (scaleQ_pos L)
        let T := duration c₀ l L
        let r₀ := (L^78)⁻¹
        let P := principalProjection x y
        let Z := modeTerminal x y
        ∃ (X : ℝ → FullGraph (density φ)) (F : ℝ → ℝ → ℂ),
          S.GraphPrincipal σ w.bump.profile zero_le_one P Z g r₀ X ∧
          (∀ U, S.GraphPrincipal σ w.bump.profile zero_le_one P Z g r₀ U →
            EqOn U X (Icc a 0)) ∧
          w.ClassicalGraph S 1 X F ∧
          (∀ t ∈ Icc a 0, ∀ u ∈ domain ε, F t (-u) = -conj (F t u)) ∧
          WaveBounds a (-2*T) (-T) (scaleQ L) (scaleQ L ^ (30*⌈E⌉₊+200))
            (radius (l*scaleMu L) r₀) g X := by
  obtain ⟨c,hc',C,hc₀⟩ := normalized_moving_wave σ w.bump E hc
  refine ⟨c,hc',C,?_⟩
  filter_upwards [hc₀,eventually_ge_atTop (1:ℝ)] with L hv hL
  obtain ⟨l,x,y,z,f,hl,hx,hm,hσ,hz,hw,hp,hj,hfg,hg,hg',hX⟩ := hv
  refine ⟨l,x,y,z,f,?_⟩
  intro g
  refine ⟨hl,hx,hm,hσ,hz,hw,hp,hj,hfg,hg,hg',?_⟩
  intro a lam B v S T r₀ P Z
  obtain ⟨X,hp',huniq,href,hB⟩ := hX v
  have hl₀ := hl.pos σ w.bump.profile
  have ha : a ≤ 0 := by linarith only [v.start,(scale_duration hl₀ hL hc).1]
  have hZ := w.smooth_terminal σ (mul_pos hl₀ zero_lt_one) (principal_choice hl.small.1 hx hm)
  have h₀ := w.smooth_principal σ ha hZ hp' a (left_mem_Icc.mpr ha)
  obtain ⟨F,hF⟩ := w.classical_homogeneous S σ ha zero_le_one hp'.solution h₀
  refine ⟨X,F,hp',huniq,hF,?_,hB⟩
  obtain ⟨U,_,he⟩ := hF.lift 0
  intro t ht
  rw [← (he t ht).2]
  exact w.embed_reflection (he t ht).1 (href t)

private theorem value_sub_real {m : ℕ} (u v : Jet (domain ε) m) (r : ℝ)
    {y : ℝ} (hy : y ∈ domain ε) :
    value 0 (u - r • v) y = value 0 u y - (r:ℂ) * value 0 v y := by
  have hv (x : Jet (domain ε) m) : value 0 x y = jetAt _ m 0 ⟨y,hy⟩ x := by
    rw [value,Compactness.rep_of_mem _ hy]
    rfl
  rw [hv,hv u,hv v,map_sub,map_smul,Complex.real_smul]

/-- The same frozen and moving representatives satisfy ev:wavebounds
for each prescribed finite order once L exceeds its threshold. -/
theorem wave_bounds (M : ℕ) (E : ℝ) (hc : c₀ ∈ Ioc (0:ℝ) 1) :
    ∀ᶠ L : ℝ in atTop, ∀ {l : ℝ} {x y : Space (density φ)} {z : ℝ} {f : ℝ → ℂ},
      Tuned (density φ) (α-1) R (scaleMu L) l → ⟪Band.e (density φ),x⟫ = 1 →
      Band.Mode (density φ) (α-1) l 0 (scaleMu L) x y → ContinuousOn f (domain ε) →
      let g := graphMap σ w.bump.profile (z • growing x y)
      ((g : ℝ → ℂ) =ᵐ[both (density φ)] -f) → ‖g‖ ≤ Real.sqrt 2 →
      ∀ {a : ℝ} {lam B : ℝ → ℝ}
        (v : TimeChange.Evolution a (scaleQ L) (duration c₀ l L) l E lam B),
        let S := clockSchedule v (scaleQ_pos L)
        let T := duration c₀ l L
        let Q := scaleQ L
        let r₀ := (L^78)⁻¹
        let ρ := radius (l*scaleMu L) r₀
        let n := waveDegree α M ⌈E⌉₊
        ∀ {X : ℝ → FullGraph (density φ)} {F : ℝ → ℝ → ℂ},
          S.GraphPrincipal σ w.bump.profile zero_le_one (principalProjection x y)
            (modeTerminal x y) g r₀ X →
          w.ClassicalGraph S 1 X F →
          WaveBounds a (-2*T) (-T) Q (Q^(30*⌈E⌉₊+200)) ρ g X →
          (∀ t ∈ Icc a (-2*T), JetBound ε (F t) M (Q^n * ρ (-2*T))) ∧
          (∀ t ∈ Icc a (-T), JetBound ε (F t) M (Q^n * ρ (-T))) ∧
          (∀ t ∈ Icc (-T) 0, JetBound ε (fun u => F t u + (ρ t:ℂ)*f u) M
            (Q^(-(1/4):ℝ) * ρ t)) := by
  obtain ⟨_,hj⟩ := w.principal_jet σ M E hc
  filter_upwards [hj,eventually_ge_atTop (1:ℝ)] with L hj hL
  intro l x y z f hl hx hm hf g hfg hg a lam B v S T Q r₀ ρ n X F hX hF hB
  obtain ⟨u,hu,_,_,hY⟩ := hj z hl hx hm hg
  have he : (w.embed M u : ℝ → ℂ) =ᵐ[both (density φ)] -f := by
    rw [hu]
    exact hfg
  have hneg := w.embed_eqOn hf.neg he
  obtain ⟨Y,_,hY',hW⟩ := hY v X hX.solution hX.line hB
  have hT : 0 < T := (scale_duration (hl.pos σ w.bump.profile) hL hc).1
  have ha : a ≤ -T := by
    have hs : a < -2*T := v.start
    linarith only [hs,hT]
  have hv (t : ℝ) (ht : t ∈ Icc a 0) : value 0 (Y t) = F t :=
    ClassicalGraph.identify w S hF ht (hY' t ht)
  refine ⟨?_,?_,?_⟩
  · intro t ht
    refine ⟨Y t,hW.initial t ht,?_⟩
    exact fun _ _ => congrFun (hv t (Icc_subset_Icc_right (by linarith only [hT]) ht)) _
  · intro t ht
    refine ⟨Y t,hW.early t ht,?_⟩
    exact fun _ _ => congrFun (hv t (Icc_subset_Icc_right (neg_nonpos.mpr hT.le) ht)) _
  · intro t ht
    refine ⟨Y t - ρ t • u,hW.late t ht,?_⟩
    intro r hr
    rw [value_sub_real _ _ _ hr,hv t (Icc_subset_Icc_left ha ht),hneg hr,
      Pi.neg_apply,mul_neg,sub_neg_eq_add]

end GsqgSingular.Propagator.StripProfile
