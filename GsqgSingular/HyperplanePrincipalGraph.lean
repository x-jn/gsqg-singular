module

public import GsqgSingular.HyperplanePrincipal
public import GsqgSingular.HyperplaneGraphProjection

@[expose] public section

/-!
# The principal graph wave

The selected solution is real in the invariant coordinates. Its
graph has conjugate-odd reflection. The uniqueness below holds among
all complex graph solutions satisfying the line and projection
conditions, without imposing the reflection as a hypothesis.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open MeasureTheory Filter Set GsqgSingular.Propagator
open Band (Scales Profile Space both)
open scoped ComplexConjugate RealInnerProductSpace
open FirstScale (duration)

variable {ν : Measure ℝ} {q R ε a t δ k r₀ c₀ : ℝ}

theorem WaveBounds.graph (s : Scales q R ε) (p : Profile ε ν)
    {d e Q T : ℝ} {ρ : ℝ → ℝ} {g : Graph ν} {X : ℝ → Graph ν}
    (h : WaveBounds a d e Q T ρ g X) :
    WaveBounds a d e Q T ρ (graphMap s p g) (fun r => graphMap s p (X r)) := by
  constructor
  · intro r hr
    rw [graphMap_norm,graphMap_norm]
    exact (mul_le_mul_of_nonneg_left (h.initial_window r hr)
      (Real.sqrt_nonneg 2)).trans_eq (by ring)
  · intro r hr
    rw [← map_smul,← map_sub,graphMap_norm,graphMap_norm]
    exact (mul_le_mul_of_nonneg_left (h.double r hr) (Real.sqrt_nonneg 2)).trans_eq (by ring)
  · intro r hr
    rw [graphMap_norm,graphMap_norm]
    exact (mul_le_mul_of_nonneg_left (h.early r hr) (Real.sqrt_nonneg 2)).trans_eq (by ring)
  · intro r hr
    rw [← map_smul,← map_sub,graphMap_norm,graphMap_norm]
    exact (mul_le_mul_of_nonneg_left (h.late r hr) (Real.sqrt_nonneg 2)).trans_eq (by ring)

variable [IsProbabilityMeasure ν]

namespace Schedule

variable (w : Schedule a t δ) (s : Scales q R ε) (p : Profile ε ν) (hk : 0 ≤ k)

structure GraphPrincipal (P : Graph ν →L[ℝ] Graph ν) (Y : Graph ν)
    (g : FullGraph ν) (r₀ : ℝ) (X : ℝ → FullGraph ν) : Prop where
  solution : w.GraphSolution q k 0 a (X a) X
  line : ∃ c : ℂ, X a = c • graphFlat s p (w.normalGraph s p hk Y a)
  terminal : graphProjection s p P (X t) = r₀ • g

variable {P : Graph ν →L[ℝ] Graph ν} {Y x : Graph ν} {X : ℝ → Graph ν}

theorem real_principal (h : (w.evolution s p hk).Principal P Y x r₀ X) :
    w.GraphPrincipal s p hk P Y (graphMap s p x) r₀ (fun r => graphMap s p (X r)) := by
  refine ⟨w.real_homogeneous s p hk h.orbit rfl,?_,?_⟩
  · obtain ⟨c,hc⟩ := h.line
    refine ⟨(c:ℂ) / Complex.I,?_⟩
    rw [hc]
    exact real_normal_line s p _ c
  rw [graphProjection_real,h.terminal,map_smul]

variable {w s p hk} {g : FullGraph ν} {f u : ℝ → FullGraph ν}

theorem GraphPrincipal.asLine (h : w.GraphPrincipal s p hk P Y g r₀ f)
    (hP : ∀ x, P x = 0 ↔ bracket (pairRotation _) Y x = 0) (hg : graphProjection s p P g = g) :
    w.GraphLine s p hk Y 0 (graphBracket s p (graphMap s p Y) (r₀ • g)) f :=
  ⟨h.solution,h.line,(graphProjection_terminal s p hP
    (by rw [map_smul,hg] : graphProjection s p P (r₀ • g) = r₀ • g) _).mp h.terminal⟩

theorem GraphPrincipal.unique (hf : w.GraphPrincipal s p hk P Y g r₀ f)
    (hu : w.GraphPrincipal s p hk P Y g r₀ u) (hat : a ≤ t) (hy : Y ≠ 0)
    (hP : ∀ x, P x = 0 ↔ bracket (pairRotation _) Y x = 0) (hg : graphProjection s p P g = g) :
    EqOn f u (Icc a t) :=
  (hf.asLine hP hg).unique (hu.asLine hP hg) hat hy intervalIntegrable_const

end Schedule

theorem principal_graph (s : Scales q R ε) (p : Profile ε ν)
    {l μ : ℝ} {x y : Space ν} {w : Schedule a 0 δ} {z : ℝ} {X : ℝ → Graph ν}
    (ha : a ≤ 0) (hl : 0 < l) (hμ : 0 < μ)
    (hx : ⟪Band.e ν,x⟫ = 1) (hm : Band.Mode ν q l 0 μ x y)
    (hv : (w.evolution s p zero_le_one).Principal (principalProjection x y)
      (modeTerminal x y) (z • growing x y) r₀ X) :
    let g := graphMap s p (z • growing x y)
    let P := principalProjection x y
    let Y := modeTerminal x y
    let f := fun r => graphMap s p (X r)
    w.GraphPrincipal s p zero_le_one P Y g r₀ f ∧
    (∀ u, w.GraphPrincipal s p zero_le_one P Y g r₀ u → EqOn u f (Icc a 0)) ∧
    ∀ r, ∀ᵐ z ∂both ν, f r (-z) = -conj (f r z) := by
  intro g P Y f
  have hp := w.real_principal s p zero_le_one hv
  have hx' : x ≠ 0 := by intro he; simp [he] at hx
  have he := mode_eigenpair s p hl le_rfl hμ hx' hm
  have hP : ∀ u, P u = 0 ↔ bracket (pairRotation _) Y u = 0 := fun _ => project_zero he.pair
  have hg : graphProjection s p P g = g := by
    unfold g P principalProjection
    rw [graphProjection_real,map_smul,project_apply,div_self he.pair,one_smul]
  exact ⟨hp,fun _ hu => hu.unique hp ha (modeTerminal_ne hx' _) hP hg,
    fun r => graphMap_reflection s p (X r)⟩

end GsqgSingular.Hyperplane
