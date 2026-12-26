module

public import GsqgSingular.HyperplaneFullTrace
public import GsqgSingular.HyperplaneResolventSymmetry

@[expose] public section

/-!
# Signed Fourier coefficients for the moving graph equation

Pointwise conjugation is an isometric real-linear involution on the
graph Hilbert space. It sends the full generator and the differentiated
source at k to the corresponding quantities at −k.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open Set MeasureTheory Filter GsqgSingular.Propagator
open scoped ComplexConjugate
open Band (both Scales Profile)

variable {ν : Measure ℝ} {q R ε a t δ k u : ℝ}

def graphConjLinear (ν : Measure ℝ) : FullGraph ν →ₗ[ℝ] FullGraph ν where
  toFun f := Star.star f
  map_add' f g := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_star (f+g),Lp.coeFn_add f g,
      Lp.coeFn_add (Star.star f) (Star.star g),Lp.coeFn_star f,Lp.coeFn_star g]
      with z h₀ h₁ h₂ h₃ h₄
    rw [h₀,h₂,Pi.add_apply,h₃,h₄]
    change conj ((f+g) z) = conj (f z) + conj (g z)
    rw [h₁,Pi.add_apply,map_add]
  map_smul' c f := by
    rw [RingHom.id_apply]
    apply Lp.ext
    filter_upwards [Lp.coeFn_star (c • f),Lp.coeFn_smul c f,
      Lp.coeFn_smul c (Star.star f),Lp.coeFn_star f] with z h₀ h₁ h₂ h₃
    rw [h₀,h₂,Pi.smul_apply,h₃]
    change conj ((c • f : FullGraph ν) z) = c • conj (f z)
    rw [h₁,Pi.smul_apply,Complex.real_smul,Complex.real_smul,map_mul,Complex.conj_ofReal]

theorem graphConjLinear_norm (f : FullGraph ν) : ‖graphConjLinear ν f‖ = ‖f‖ := by
  apply Lp.norm_eq_norm_of_ae_eq
  filter_upwards [Lp.coeFn_star f] with z hz
  change ‖(Star.star f : FullGraph ν) z‖ = _
  rw [hz]
  exact Complex.norm_conj _

def graphConj (ν : Measure ℝ) : FullGraph ν →L[ℝ] FullGraph ν :=
  (graphConjLinear ν).mkContinuous 1 (fun f => by rw [one_mul,graphConjLinear_norm])

theorem graphConj_ae (f : FullGraph ν) :
    ∀ᵐ z ∂both ν, graphConj ν f z = conj (f z) :=
  Lp.coeFn_star f

theorem graphConj_norm (f : FullGraph ν) : ‖graphConj ν f‖ = ‖f‖ := graphConjLinear_norm f

theorem graphConj_sq (f : FullGraph ν) : graphConj ν (graphConj ν f) = f :=
  star_star f

theorem graphConj_smul (c : ℂ) (f : FullGraph ν) :
    graphConj ν (c • f) = conj c • graphConj ν f := by
  apply Lp.ext
  filter_upwards [graphConj_ae (c • f),graphConj_ae f,Lp.coeFn_smul c f,
    Lp.coeFn_smul (conj c) (graphConj ν f)] with z h₁ h₂ h₃ h₄
  rw [h₁,h₃,h₄,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,h₂,map_mul]

theorem graphConj_flat (s : Scales q R ε) (p : Profile ε ν) (f : FullGraph ν) :
    graphConj ν (graphFlat s p f) = graphFlat s p (graphConj ν f) := by
  apply Lp.ext
  filter_upwards [graphConj_ae (graphFlat s p f),graphConj_ae f,graphFlat_ae s p f,
    graphFlat_ae s p (graphConj ν f)] with z h₁ h₂ h₃ h₄
  rw [h₁,h₃,h₄,h₂,map_mul,Complex.conj_ofReal]

theorem graphConj_inner (f g : FullGraph ν) :
    inner ℂ (graphConj ν f) (graphConj ν g) = conj (inner ℂ f g) := by
  rw [L2.inner_def,L2.inner_def,← integral_conj]
  apply integral_congr_ae
  filter_upwards [graphConj_ae f,graphConj_ae g] with z hf hg
  rw [hf,hg,RCLike.inner_apply,RCLike.inner_apply,map_mul]

theorem graphConj_bracket (s : Scales q R ε) (p : Profile ε ν) (y x : FullGraph ν) :
    graphBracket s p (graphConj ν y) (graphConj ν x) = conj (graphBracket s p y x) := by
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  rw [← graphBracket_inner,← graphConj_flat,graphConj_inner,graphBracket_inner,
    map_mul,map_ofNat]

variable [IsProbabilityMeasure ν]

theorem graphConj_operator (s : Scales q R ε) (p : Profile ε ν) (k B : ℝ) (f : FullGraph ν) :
    graphConj ν (graphOperator s p k B f) = graphOperator s p (-k) B (graphConj ν f) := by
  apply Lp.ext
  filter_upwards [graphConj_ae (graphOperator s p k B f),graphConj_ae f,
    graphOperator_ae s p k B f,graphOperator_ae s p (-k) B (graphConj ν f)]
    with z hc hf h₁ h₂
  rw [hc,h₁.2,h₂.2,← (action_conj ν q k B f z h₁.1).2]
  have hr : Band.graphRow q (-k) (graphConj ν f) z =ᵐ[both ν]
      Band.graphRow q (-k) (fun t => conj (f t)) z := by
    filter_upwards [graphConj_ae f] with t ht
    rw [Band.graphRow,Band.graphRow,ht]
  rw [Band.graphAction,Band.graphAction,integral_congr_ae hr,hf]

namespace Schedule

variable (w : Schedule a t δ) (s : Scales q R ε) (p : Profile ε ν)

omit [IsProbabilityMeasure ν] in
theorem graphForcing_conj (k : ℝ) (N : ℝ → FullGraph ν) (r : ℝ) :
    graphConj ν (w.graphForcing k N r) = w.graphForcing (-k) (fun u => graphConj ν (N u)) r := by
  rw [graphForcing,graphForcing,graphConj_smul,map_mul,Complex.conj_I,Complex.conj_ofReal,
    mul_neg,Complex.ofReal_neg,mul_neg,neg_mul]

theorem graphField_conj (k r : ℝ) (x : FullGraph ν) :
    graphConj ν (w.graphField s p k r x) = w.graphField s p (-k) r (graphConj ν x) := by
  rw [graphField,graphField,graphConj_operator,mul_neg]

variable {w} {x : FullGraph ν} {N f : ℝ → FullGraph ν}

include s p in
theorem GraphSolution.conjugate (h : w.GraphSolution q k N u x f) :
    w.GraphSolution q (-k) (fun r => graphConj ν (N r)) u (graphConj ν x)
      (fun r => graphConj ν (f r)) := by
  rw [w.graphSolution_iff s p] at h ⊢
  have he := intertwine (B := w.graphField s p (-k)) (graphConj ν)
    (fun r _ => w.graphField_conj s p k r) h
  rw [show (fun r => graphConj ν (w.graphForcing k N r)) =
    w.graphForcing (-k) (fun r => graphConj ν (N r)) from funext (w.graphForcing_conj k N)]
    at he
  exact he

include s p in
theorem zero_graph (w : Schedule a t δ) (N : ℝ → FullGraph ν) (u : ℝ) :
    w.GraphSolution q 0 N u 0 0 := by
  rw [w.graphSolution_iff s p]
  refine ⟨ContDiffOn.absolutelyContinuousOnInterval contDiffOn_const,rfl,Eventually.of_forall ?_⟩
  intro r _
  simp only [Pi.zero_apply,map_zero,graphForcing,mul_zero,Complex.ofReal_zero,
    zero_smul,add_zero]
  exact hasDerivAt_const r (0 : FullGraph ν)

end Schedule
end GsqgSingular.Hyperplane
