/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.MonotoneBandSigned
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.InnerProductSpace.LinearMap

@[expose] public section

/-!
# Analytic two-dimensional projection across a positive threshold

Work in the real coordinates (P,iQ). The two rank-one factors
give a projection for the pair as a whole. Coordinates on its range
reduce the divided generator to (a,b) ↦ (b,t a), where t is the
signed continuation of the squared phase rate. At t = 0 this gives
the single nilpotent Jordan block directly.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace Topology
namespace GsqgSingular.Band

variable {q R ε : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] {z : ℝ × ℝ}
  {s : Scales q R ε} {p : Profile ε ν} {t : ℝ} {x y : Space ν}

def pairProjection (x y : Space ν) :
    Space ν × Space ν →L[ℝ] Space ν × Space ν :=
  (InnerProductSpace.rankOne ℝ x y).prodMap (InnerProductSpace.rankOne ℝ y x)

def pairEmbed (x y : Space ν) : ℝ × ℝ →L[ℝ] Space ν × Space ν :=
  (ContinuousLinearMap.toSpanSingleton ℝ x).prodMap (ContinuousLinearMap.toSpanSingleton ℝ y)

def pairCoord (x y : Space ν) : Space ν × Space ν →L[ℝ] ℝ × ℝ :=
  (innerSL ℝ y).prodMap (innerSL ℝ x)

def pairGenerator (s : Scales q R ε) (p : Profile ε ν) (z : ℝ × ℝ)
    (u : Space ν × Space ν) :=
  (formOp s p z.1 z.2 0 u.2,-formOp s p z.1 z.2 2 u.1)

omit [IsProbabilityMeasure ν] in
theorem pairProjection_eq (x y : Space ν) (u : Space ν × Space ν) :
    pairProjection x y u = pairEmbed x y (pairCoord x y u) := rfl

theorem SignedPhase.coord_embed (h : SignedPhase s p z t x y) (a : ℝ × ℝ) :
    pairCoord x y (pairEmbed x y a) = a := by
  change (⟪y,a.1 • x⟫_ℝ,⟪x,a.2 • y⟫_ℝ) = a
  rw [real_inner_smul_right,real_inner_smul_right,real_inner_comm x y,h.pair,mul_one,mul_one]

theorem SignedPhase.projection_idem (h : SignedPhase s p z t x y)
    (u : Space ν × Space ν) :
    pairProjection x y (pairProjection x y u) = pairProjection x y u := by
  simp only [pairProjection_eq,h.coord_embed]

theorem SignedPhase.projection_range (h : SignedPhase s p z t x y)
    (u : Space ν × Space ν) :
    pairProjection x y u = u ↔ ∃! a : ℝ × ℝ, pairEmbed x y a = u := by
  constructor
  · intro hu
    refine ⟨pairCoord x y u,hu,fun a ha => ?_⟩
    rw [← ha,h.coord_embed]
  rintro ⟨a,rfl,_⟩
  rw [pairProjection_eq,h.coord_embed]

theorem SignedPhase.generator_embed (h : SignedPhase s p z t x y) (a : ℝ × ℝ) :
    pairGenerator s p z (pairEmbed x y a) = pairEmbed x y (a.2,t * a.1) := by
  change (formOp s p z.1 z.2 0 (a.2 • y),-formOp s p z.1 z.2 2 (a.1 • x)) =
    (a.2 • x,(t*a.1) • y)
  rw [map_smul,map_smul,h.response,h.eqn,neg_smul,smul_neg,neg_neg,smul_smul,mul_comm]

theorem SignedPhase.coord_generator (h : SignedPhase s p z t x y)
    (u : Space ν × Space ν) :
    pairCoord x y (pairGenerator s p z u) =
      ((pairCoord x y u).2,t * (pairCoord x y u).1) := by
  have hK : ⟪formOp s p z.1 z.2 0 y,u.2⟫_ℝ = ⟪y,formOp s p z.1 z.2 0 u.2⟫_ℝ :=
    formOp_symmetric s p _ _ _ _ _
  have hD : ⟪formOp s p z.1 z.2 2 x,u.1⟫_ℝ = ⟪x,formOp s p z.1 z.2 2 u.1⟫_ℝ :=
    formOp_symmetric s p _ _ _ _ _
  change (⟪y,formOp s p z.1 z.2 0 u.2⟫_ℝ,⟪x,-formOp s p z.1 z.2 2 u.1⟫_ℝ) =
    (⟪x,u.2⟫_ℝ,t * ⟪y,u.1⟫_ℝ)
  rw [← hK,h.response,inner_neg_right,← hD,h.eqn,real_inner_smul_left,neg_mul,neg_neg]

theorem SignedPhase.projection_commutes (h : SignedPhase s p z t x y)
    (u : Space ν × Space ν) :
    pairProjection x y (pairGenerator s p z u) = pairGenerator s p z (pairProjection x y u) := by
  rw [pairProjection_eq,h.coord_generator,pairProjection_eq,h.generator_embed]

omit [IsProbabilityMeasure ν] in
theorem pairProjection_analyticAt {X Y : ℝ × ℝ → Space ν}
    (hx : AnalyticAt ℝ X z) (hy : AnalyticAt ℝ Y z) :
    AnalyticAt ℝ (fun w => pairProjection (X w) (Y w)) z := by
  let P : Space ν →L[ℝ] Space ν →L[ℝ] Space ν →L[ℝ] Space ν :=
    InnerProductSpace.rankOne ℝ
  have ha : AnalyticAt ℝ (fun w => P (X w) (Y w)) z :=
    (P.analyticAt_bilinear (X z,Y z)).comp₂ hx hy
  have hb : AnalyticAt ℝ (fun w => P (Y w) (X w)) z :=
    (P.analyticAt_bilinear (Y z,X z)).comp₂ hy hx
  exact ((ContinuousLinearMap.prodMapL ℝ (Space ν) (Space ν) (Space ν) (Space ν)).analyticAt _
    ).comp (ha.prod hb)

theorem phaseProjection_analytic_extension (s : Scales q R ε) (p : Profile ε ν)
    (hz : z ∈ activeBand ν q) :
    ∃ (T : ℝ × ℝ → ℝ) (X Y : ℝ × ℝ → Space ν),
      AnalyticAt ℝ T z ∧ AnalyticAt ℝ (fun w => pairProjection (X w) (Y w)) z ∧
      (∀ w ∈ activeBand ν q, T w = tauSq ν q w.1 w.2 ∧
        X w = phaseXi s p w ∧ Y w = phaseEta s p w) ∧
      ∀ᶠ w in 𝓝 z, SignedPhase s p w (T w) (X w) (Y w) ∧
        (∀ u, pairProjection (X w) (Y w) (pairProjection (X w) (Y w) u) =
            pairProjection (X w) (Y w) u) ∧
        (∀ u, pairProjection (X w) (Y w) (pairGenerator s p w u) =
            pairGenerator s p w (pairProjection (X w) (Y w) u)) ∧
        (∀ a, pairCoord (X w) (Y w) (pairEmbed (X w) (Y w) a) = a) ∧
        (∀ a, pairGenerator s p w (pairEmbed (X w) (Y w) a) =
            pairEmbed (X w) (Y w) (a.2,T w * a.1)) ∧
        (0 ≤ w.2 → kc ν q w.2 < w.1 → T w < 0) := by
  obtain ⟨T,X,Y,ht,hx,hy,he,hh⟩ := phase_analytic_extension s p hz
  exact ⟨T,X,Y,ht,pairProjection_analyticAt hx hy,he,
    hh.mono fun _ h => ⟨h,h.projection_idem,h.projection_commutes,h.coord_embed,
      h.generator_embed,h.neg_above⟩⟩

end GsqgSingular.Band
