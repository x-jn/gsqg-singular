/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialChoiceWaves

@[expose] public section

/-! # A quantitative gain on a nonautonomous homogeneous orbit -/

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

theorem initial_positive (w : StripProfile α ε φ) (σ : Band.Scales (α-1) R ε)
    (A : Motion L E) {X : ℝ → FullGraph (density φ)}
    (hX : A.schedule.GraphSolution (α-1) 1 0 A.s (X A.s) X) (hx : X 0 ≠ 0) :
    0 < ‖X A.s‖ := by
  have hh := (A.schedule.graphSolution_iff σ w.bump.profile 1).mp hX
  have hF : A.schedule.graphForcing 1 (0 : ℝ → FullGraph (density φ)) = fun _ => 0 := by
    funext r
    simp only [Hyperplane.Schedule.graphForcing,Pi.zero_apply,smul_zero]
  rw [hF] at hh
  have hA := A.schedule.graphField_continuousOn σ w.bump.profile zero_le_one
  have hs : A.s ∈ Icc A.s (0:ℝ) := left_mem_Icc.mpr A.negative.le
  have he := Propagator.solves_unique hA intervalIntegrable_const hs hh
    (Propagator.flow_solves hA hs (X A.s))
  apply norm_pos_iff.mpr
  intro h
  apply hx
  have eq := he (right_mem_Icc.mpr A.negative.le)
  dsimp only at eq
  rw [eq,h,map_zero]

theorem Frozen.amplified {k : ℝ} (hprice :
      scaleQ L ^ waveDegree α M ⌈E⌉₊ ≤ Real.exp ((2*c₀-k)*L)) (A : Motion L E) (hl : A.f = W.l) (hc : A.c₀ = c₀)
    (hd : scaleQ L ^ (-(1/4):ℝ) ≤ d/2) (hd' : 0 < d) :
    ∃ X : ℝ → FullGraph (density φ),
      A.schedule.GraphPrincipal σ w.bump.profile zero_le_one
        (principalProjection W.x W.y) (modeTerminal W.x W.y)
        (graphMap σ w.bump.profile (W.z • growing W.x W.y)) ((L^78)⁻¹) X ∧
      Principal.Lifted w A W.u X ∧
      0 < ‖X A.s‖ ∧
      ‖X A.s‖ ≤ Real.sqrt 2 * ((L^78)⁻¹ * Real.exp (-(k*L))) ∧
      Real.sqrt 2 * ((L^78)⁻¹ * (d/2)) ≤ ‖X 0‖ := by
  obtain ⟨X,hX,_,hU⟩ := W.principal A hl hc
  refine ⟨X,hX,hU,?_⟩
  obtain ⟨U,hU,_,_,he,hlate⟩ := hU
  have h₁ : 0 < L := A.positive
  have hp : 0 < (L^78)⁻¹ := by positivity
  let t : Icc A.s (0:ℝ) := ⟨0,A.negative.le,le_rfl⟩
  let r : Icc A.s (0:ℝ) := ⟨A.s,le_rfl,A.negative.le⟩

  have hbound (v : Jet (domain ε) M) : ‖w.embed M v‖ ≤ Real.sqrt 2 * ‖v‖ :=
    w.embedLinear_bound v
  have hsqrt : 0 < Real.sqrt 2 := by positivity
  have hnear : ‖U t - (L^78)⁻¹ • W.u‖ ≤ d/2 * (L^78)⁻¹ := by
    have hv := (hlate b c).1.2 t ⟨(neg_nonpos.mpr A.time_pos.le),le_rfl⟩
    change ‖U t - (A.clock α b c).r (t : ℝ) • W.u‖ ≤
      scaleQ L ^ (-(1/4):ℝ) * (A.clock α b c).r (t : ℝ) at hv
    rw [Principal.amplitude_eq] at hv
    have ht : Hyperplane.radius (A.f * scaleMu L) ((L^78)⁻¹) t = (L^78)⁻¹ := by
      simp [t,Hyperplane.radius]
    rw [ht] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right hd hp.le)
  have hlast : Real.sqrt 2 * ((L^78)⁻¹ * (d/2)) ≤ ‖X 0‖ := by
    let F := (w.embed M).restrictScalars ℝ
    have hm : Real.sqrt 2 * d ≤ ‖F W.u‖ := by
      change _ ≤ ‖w.embed M W.u‖
      rw [W.start]
      exact W.lower
    have hest : ‖F (U t - (L^78)⁻¹ • W.u)‖ ≤ Real.sqrt 2 * (d/2 * (L^78)⁻¹) :=
      (hbound _).trans (mul_le_mul_of_nonneg_left hnear hsqrt.le)
    rw [map_sub,map_smul] at hest
    have htriangle := norm_sub_norm_le ((L^78)⁻¹ • F W.u) (F (U t))
    rw [norm_smul, Real.norm_of_nonneg hp.le,norm_sub_rev] at htriangle

    have hu : F (U t) = X 0 := hU t
    rw [← hu]
    linarith only [htriangle,hest,mul_le_mul_of_nonneg_left hm hp.le]
  have hx : X 0 ≠ 0 := norm_pos_iff.mp ((show 0 < Real.sqrt 2 * ((L^78)⁻¹ * (d/2)) by
    positivity).trans_le hlast)
  refine ⟨initial_positive w σ A hX.solution hx,?_,hlast⟩
  have hr : w.embed M (U r) = X A.s := hU r
  rw [← hr]
  refine (hbound _).trans (mul_le_mul_of_nonneg_left
    ((he r A.law.start.le).trans ?_) hsqrt.le)
  refine (mul_le_mul_of_nonneg_right hprice (show 0 ≤
    Hyperplane.radius (A.f * scaleMu L) ((L^78)⁻¹)
      (-2 * duration A.c₀ A.f L) from mul_nonneg hp.le (Real.exp_pos _).le)).trans ?_
  have htime : A.f * scaleMu L * duration A.c₀ A.f L = c₀ * L := by
    rw [← growth_eq,← hc]
    exact A.growth_duration α b c
  rw [Hyperplane.radius, mul_left_comm,← Real.exp_add,
    show (2*c₀-k)*L + A.f * scaleMu L * (-2 * duration A.c₀ A.f L) = -(k*L) by
      linarith only [htime]]

end GsqgSingular.TrialChoice
