/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialChoiceProjection
public import GsqgSingular.TrialChoiceGain

@[expose] public section

/-! # Upper and lower terminal gains on a single selected orbit -/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.TrialChoice

open MeasureTheory Horizontal.VerticalJet
open LateGraph Propagator Hyperplane Carrier
open StripProfile (waveDegree)
open FirstScale (duration)
open Band (density both JetBound SmoothWave)
open PacketBudget (coefficientData)
open scoped ComplexConjugate RealInnerProductSpace

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000

variable {α ε R L E B ρ c₀ d C : ℝ} {φ : ℝ → ℝ} {M m p b c : ℕ}
    {H : ℕ → ℝ} {D : coefficientData} {C₂ C₁ CQ : ℕ → ℕ → ℝ}
    {w : StripProfile α ε φ} {σ : Band.Scales (α-1) R ε}
    [IsProbabilityMeasure (density φ)]

variable (W : Frozen w σ p M m b c E B ρ c₀ d C H D C₂ C₁ CQ L)

theorem projection_budget (w : StripProfile α ε φ) (σ : Band.Scales (α-1) R ε) :
    ∃ V > 0, ∀ {L l : ℝ} {x y : Band.Space (density φ)},
      1 ≤ L → Tuned (density φ) (α-1) R (scaleMu L) l →
      ⟪Band.e (density φ),x⟫ = 1 → Band.Mode (density φ) (α-1) l 0 (scaleMu L) x y →
      ‖principalProjection x y‖ ≤ V * L^40 := by
  obtain ⟨A,hA,ha⟩ := mode_line_uniform σ w.bump.profile
  have hp := zero_lt_one.trans_le hA
  let F := 3/4 * Band.kc (density φ) (α-1) 0
  have hκ := Band.kc_pos σ w.bump.profile le_rfl (Band.Bstar_pos σ w.bump.profile)
  have hF : 0 < F := by unfold F; positivity
  refine ⟨A^2 * (1+A) * (2+F⁻¹),by positivity,?_⟩
  intro L l x y hL ht hx hm
  have hl := ht.pos σ w.bump.profile
  have h := ha hl ht.small.1 hx hm
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v

  have hcost : projectionCost A (scaleMu L) ≤ A^2 * (1+A) * L^40 := by
    rw [projectionCost,scaleMu,div_inv_eq_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg A)
    rw [add_mul,one_mul]
    exact add_le_add (one_le_pow₀ hL) le_rfl
  have hstar : star l v ≤ (2 + F⁻¹) * ‖v‖ :=
    (star_le hl v).trans
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl (inv_anti₀ hF ht.lower)) (norm_nonneg _))
  exact (h.plus v).trans ((mul_le_mul hcost hstar (star_nonneg hl v)
    (by positivity)).trans_eq (by ring))

theorem Frozen.terminal_error (A : Motion L E) {X : ℝ → FullGraph (density φ)}
    (hU : Principal.Lifted w A W.u X) :
    |‖X 0‖ - (L^78)⁻¹ * ‖w.embed M W.u‖| ≤
      Real.sqrt 2 * (scaleQ L ^ (-(1/4):ℝ) * (L^78)⁻¹) := by
  obtain ⟨U,hU,_,_,_,hlate⟩ := hU
  have h₁ : 0 < L := A.positive
  have hp : 0 < (L^78)⁻¹ := by positivity
  let t : Icc A.s (0:ℝ) := ⟨0,A.negative.le,le_rfl⟩
  have hv := (hlate b c).1.2 t ⟨(neg_nonpos.mpr A.time_pos.le),le_rfl⟩
  change ‖U t - (A.clock α b c).r (t : ℝ) • W.u‖ ≤
    scaleQ L ^ (-(1/4):ℝ) * (A.clock α b c).r (t : ℝ) at hv
  rw [Principal.amplitude_eq] at hv
  have ht : Hyperplane.radius (A.f * scaleMu L) ((L^78)⁻¹) t = (L^78)⁻¹ := by
    simp [t,Hyperplane.radius]
  rw [ht] at hv

  let F := (w.embed M).restrictScalars ℝ
  have he : ‖F (U t - (L^78)⁻¹ • W.u)‖ ≤
      Real.sqrt 2 * (scaleQ L ^ (-(1/4):ℝ) * (L^78)⁻¹) :=
    (w.embedLinear_bound _).trans (mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _))
  have hu : F (U t) = X 0 := hU t
  rw [map_sub,map_smul,hu] at he
  have hb := (abs_norm_sub_norm_le (X 0) ((L^78)⁻¹ • F W.u)).trans he
  rw [norm_smul,Real.norm_of_nonneg hp.le] at hb
  exact hb

theorem Frozen.initial_size (A : Motion L E) {X : ℝ → FullGraph (density φ)}
    (hX : A.schedule.GraphPrincipal σ w.bump.profile zero_le_one
      (principalProjection W.x W.y) (modeTerminal W.x W.y)
      (graphMap σ w.bump.profile (W.z • growing W.x W.y)) ((L^78)⁻¹) X) :
    let S := A.schedule.evolution σ w.bump.profile zero_le_one
    let Y := modeTerminal W.x W.y
    ‖X A.s‖ * ‖principalProjection W.x W.y‖ * ‖S.auxiliary Y A.s‖ =
      (L^78)⁻¹ * ‖w.embed M W.u‖ * ‖Y‖ := by
  intro S Y
  rw [W.start]
  have hL := A.positive
  exact graph_incoming σ w.bump.profile A.negative.le (W.tuned.pos σ w.bump.profile)
    W.tuned.small.1 (by positivity) W.unit W.mode hX

end GsqgSingular.TrialChoice
