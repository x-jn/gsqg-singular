module

public import GsqgSingular.HyperplaneFlat

@[expose] public section

/-!
# Backward normals in the full graph space

For a real terminal direction both quadratures share a single
homogeneous propagator. Their two real line coefficients combine
into a single complex coefficient on the flat graph.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open MeasureTheory Set Filter GsqgSingular.Propagator
open Band (Scales Profile)

variable {ν : Measure ℝ} {q R ε a t δ k u M : ℝ}

theorem graphMap_ne_zero (s : Scales q R ε) (p : Profile ε ν) {x : Graph ν} (hx : x ≠ 0) :
    graphMap s p x ≠ 0 :=
  fun h => hx (graphMap_injective s p (h.trans (map_zero _).symm))

theorem real_normal_line (s : Scales q R ε) (p : Profile ε ν) (x : Graph ν) (d : ℝ) :
    graphMap s p (d • (pairRotation _).op x) =
      ((d:ℂ) / Complex.I) • graphFlat s p (graphMap s p x) := by
  rw [graphFlat_real,smul_smul,div_mul_cancel₀ _ Complex.I_ne_zero,map_smul]
  exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _

theorem double_normal_line (s : Scales q R ε) (p : Profile ε ν) {X : Pair (Graph ν)}
    {x : Graph ν} {c d : ℝ} (h₁ : X.fst = c • (pairRotation _).op x)
    (h₂ : X.snd = d • (pairRotation _).op x) :
    ∃ z : ℂ, graphEquiv s p X = z • graphFlat s p (graphMap s p x) := by
  refine ⟨(c:ℂ) / Complex.I + Complex.I * ((d:ℂ) / Complex.I),?_⟩
  change graphMap s p X.fst + Complex.I • graphMap s p X.snd = _
  rw [h₁,h₂,real_normal_line,real_normal_line,add_smul,mul_smul]

variable [IsProbabilityMeasure ν]

namespace Schedule

variable (w : Schedule a t δ) (s : Scales q R ε) (p : Profile ε ν) (hk : 0 ≤ k)

theorem real_intertwine (r : ℝ) (x : Graph ν) :
    graphMap s p ((w.evolution s p hk).A r x) =
      w.graphField s p k r (graphMap s p x) := by
  have h := w.graph_intertwine s p hk r (realCopy x)
  rw [graphEquiv_realCopy,Evolution.complexified_A] at h
  let A := (w.evolution s p hk).A r
  change graphEquiv s p (WithLp.toLp 2 (A x,A 0)) = _ at h
  rw [map_zero] at h
  exact (graphEquiv_realCopy s p _).symm.trans h

theorem real_homogeneous {X : ℝ → Graph ν} {x : Graph ν}
    (h : (w.evolution s p hk).Orbit 0 X) (hu : X u = x) :
    w.GraphSolution q k 0 u (graphMap s p x) (fun r => graphMap s p (X r)) := by
  rw [w.graphSolution_iff s p]
  have hx : Propagator.Solves (w.evolution s p hk).A 0 a t u x X := ⟨h.1,hu,h.2⟩
  have he := intertwine (B := w.graphField s p k) (graphMap s p)
    (fun r _ => w.real_intertwine s p hk r) hx
  have hz : (fun _ : ℝ => graphMap s p 0) = w.graphForcing k (0 : ℝ → FullGraph ν) := by
    funext r
    simp only [graphForcing,Pi.zero_apply,smul_zero,map_zero]
  simp only [Pi.zero_apply] at he
  rw [hz] at he
  exact he

def normalGraph (Y : Graph ν) (r : ℝ) : FullGraph ν :=
  graphMap s p ((w.evolution s p hk).auxiliary Y r)

theorem normalGraph_solves (hat : a ≤ t) (Y : Graph ν) :
    w.GraphSolution q k 0 t (graphMap s p Y) (w.normalGraph s p hk Y) :=
  w.real_homogeneous s p hk ((w.evolution s p hk).auxiliary_orbit hat Y)
    ((w.evolution s p hk).auxiliary_final hat Y)

theorem normalGraph_nonzero {Y : Graph ν} (hy : Y ≠ 0) (hu : u ∈ Icc a t) :
    w.normalGraph s p hk Y u ≠ 0 :=
  graphMap_ne_zero s p ((w.evolution s p hk).auxiliary_nonzero hy hu)

theorem normalGraph_bound (hB : (w.evolution s p hk).Bounds M) {Y : Graph ν}
    (ht : (w.evolution s p hk).NonnegOnPlane t Y) (hu : u ∈ Icc a t) :
    ‖w.normalGraph s p hk Y u‖ ≤
      Real.sqrt (factor (δ/2) M) * ‖w.normalGraph s p hk Y a‖ := by
  have ha := left_mem_Icc.mpr (hu.1.trans hu.2)
  have h := ((Evolution.hyperplane hB ht ha).2 u hu).2
  rw [normalGraph,normalGraph,graphMap_norm,graphMap_norm,mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)

end Schedule
end GsqgSingular.Hyperplane
