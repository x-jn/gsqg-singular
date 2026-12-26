/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.HyperplanePrincipalGraph

@[expose] public section

/-! # Exact normalization of the incoming homogeneous orbit -/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.TrialChoice

open MeasureTheory Hyperplane
open scoped RealInnerProductSpace

section Hilbert
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem projection_size (J : Rotation V) (g Y : V) :
    ‖project J g Y‖ = |bracket J Y g|⁻¹ * ‖Y‖ * ‖g‖ := by
  rw [project,ContinuousLinearMap.norm_smulRight_apply,norm_smul,innerSL_apply_norm,
    J.norm,Real.norm_eq_abs,abs_inv]

variable [CompleteSpace V] {s t b : ℝ}

/-- The incoming amplitude is controlled by the angle between the two
eigenspaces and by the backward orbit of the terminal vector. -/
theorem incoming (S : Evolution V s t b) (hs : s ≤ t) {Y g : V}
    (hy : Y ≠ 0) (hp : bracket S.J Y g ≠ 0) (z : ℝ) {r₀ : ℝ} (hr : 0 < r₀) :
    ‖S.wave Y (z • g) r₀ s‖ * ‖project S.J g Y‖ * ‖S.auxiliary Y s‖ =
      r₀ * ‖z • g‖ * ‖Y‖ := by
  have hn := S.auxiliary_nonzero hy (left_mem_Icc.mpr hs)
  have hv (v : ℝ) : target S.J (S.auxiliary Y) (0 : ℝ → V) t v s = v := by
    simp [target, bracket]

  have hn' : ‖S.auxiliary Y s‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  have hp' : |bracket S.J Y g| ≠ 0 := abs_ne_zero.mpr hp
  rw [Evolution.wave,S.selected_initial hs (F := 0) Y (bracket S.J Y (r₀ • z • g)) intervalIntegrable_const,Evolution.initial,hv,normal_norm S.J hn,
    projection_size,bracket_smul_right,bracket_smul_right,abs_mul,abs_mul,
    abs_of_pos hr,norm_smul,Real.norm_eq_abs]
  field_simp

end Hilbert

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {q R ε a δ l μ z r₀ : ℝ}
  {x y : Band.Space ν} {v : Schedule a 0 δ}

set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000


theorem graph_incoming (σ : Band.Scales q R ε) (p : Band.Profile ε ν)
    (ha : a ≤ 0) (hl : 0 < l) (hμ : 0 < μ) (hr : 0 < r₀)
    (hx : ⟪Band.e ν,x⟫ = 1) (hm : Band.Mode ν q l 0 μ x y)
    {X : ℝ → FullGraph ν}
    (hX : v.GraphPrincipal σ p zero_le_one (principalProjection x y) (modeTerminal x y)
      (graphMap σ p (z • growing x y)) r₀ X) :
    let S := v.evolution σ p zero_le_one
    let Y := modeTerminal x y
    ‖X a‖ * ‖principalProjection x y‖ * ‖S.auxiliary Y a‖ =
      r₀ * ‖graphMap σ p (z • growing x y)‖ * ‖Y‖ := by
  intro S Y

  have hx' : x ≠ 0 := by intro he; simp [he] at hx
  have he := mode_eigenpair σ p hl le_rfl hμ hx' hm
  have hh := (principal_solution σ p v ha hl hμ hx hm z r₀).1
  have hg := principal_graph σ p (w := v) ha hl hμ hx hm hh
  have hi := hg.2.1 _ hX (left_mem_Icc.mpr ha)
  have hi' := incoming S ha (modeTerminal_ne hx' y) (g := growing x y) he.pair z hr
  change X a = graphMap σ p (S.wave Y (z • growing x y) r₀ a) at hi
  rw [hi,graphMap_norm,graphMap_norm]
  change ‖S.wave Y (z • growing x y) r₀ a‖ * ‖principalProjection x y‖ *
    ‖S.auxiliary Y a‖ = r₀ * ‖z • growing x y‖ * ‖Y‖ at hi'
  linear_combination Real.sqrt 2 * hi'

end GsqgSingular.TrialChoice
