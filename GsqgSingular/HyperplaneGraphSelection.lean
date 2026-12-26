module

public import GsqgSingular.HyperplaneComplexify

@[expose] public section

/-! # Selection directly in the full graph space

The forcing carries iκ. When a graph normal is supplied in the full
strip norm, the terminal input to ev:bound is twice the absolute value
of its pairing divided by this norm. One factor √2 comes from each
direction of the passage between the two norms.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open MeasureTheory Set Filter GsqgSingular.Propagator
open Band (Scales Profile)

variable {ν : Measure ℝ} {q R ε a t δ k u M : ℝ}

def graphBracket (s : Scales q R ε) (p : Profile ε ν) (y x : FullGraph ν) : ℂ :=
  hBracket (doubleRotation (pairRotation _)) (unitI _) ((graphEquiv s p).symm y)
    ((graphEquiv s p).symm x)

theorem graphBracket_pair (s : Scales q R ε) (p : Profile ε ν) (y x : Pair (Graph ν)) :
    graphBracket s p (graphEquiv s p y) (graphEquiv s p x) =
      hBracket (doubleRotation (pairRotation _)) (unitI _) y x := by
  rw [graphBracket,ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]

namespace Schedule

variable (w : Schedule a t δ) (s : Scales q R ε) (p : Profile ε ν)

def asEnergy (k : ℝ) (N : ℝ → FullGraph ν) (r : ℝ) :=
  (graphEquiv s p).symm (w.graphForcing k N r)

theorem asEnergy_integrable (hat : a ≤ t) (k : ℝ) {N : ℝ → FullGraph ν}
    (hN : IntervalIntegrable N volume a t) : IntervalIntegrable (w.asEnergy s p k N) volume a t :=
  integrable_map_time (graphEquiv s p).symm.toContinuousLinearMap
    (w.graphForcing_integrable hat k hN)

theorem graph_data (k : ℝ) (N : ℝ → FullGraph ν) (y : FullGraph ν) (z : ℂ) :
    Real.sqrt 2 * hData a t ((graphEquiv s p).symm y) z (w.asEnergy s p k N) =
      2 * ‖z‖ / ‖y‖ + ∫ r in a..t, |w.lam r*k| * ‖N r‖ := by
  have h : ∀ r, Real.sqrt 2 * ‖w.asEnergy s p k N r‖ = |w.lam r*k| * ‖N r‖ := by
    intro r
    rw [asEnergy,← graphEquiv_norm s p,ContinuousLinearEquiv.apply_symm_apply,
      w.graphForcing_norm]
  rw [hData,mul_add,← intervalIntegral.integral_const_mul]
  simp_rw [h]
  rw [graphEquiv_symm_norm,div_eq_mul_inv,mul_inv,inv_inv,div_eq_mul_inv]
  have hsq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  linarith only [congrArg (fun u => u * ‖z‖ * ‖y‖⁻¹) hsq]

variable [IsProbabilityMeasure ν]

theorem graph_intertwine (hk : 0 ≤ k) (r : ℝ) (x : Pair (Graph ν)) :
    graphEquiv s p ((w.evolution s p hk).complexified.A r x) =
      w.graphField s p k r (graphEquiv s p x) := by
  rw [Evolution.complexified_A]
  exact (graphOperator_apply s p _ _ x).symm

theorem solve_to_graph (hk : 0 ≤ k) {N : ℝ → FullGraph ν} {X : ℝ → Pair (Graph ν)}
    {x : Pair (Graph ν)}
    (h : Propagator.Solves (w.evolution s p hk).complexified.A
      (w.asEnergy s p k N) a t u x X) :
    w.GraphSolution q k N u (graphEquiv s p x) (fun r => graphEquiv s p (X r)) := by
  rw [w.graphSolution_iff s p]
  have he := intertwine (B := w.graphField s p k) (graphEquiv s p).toContinuousLinearMap
    (fun r _ => w.graph_intertwine s p hk r) h
  have hf : (fun r => (graphEquiv s p).toContinuousLinearMap (w.asEnergy s p k N r)) =
      w.graphForcing k N := funext fun _ => (graphEquiv s p).apply_symm_apply _
  rw [hf] at he
  exact he

theorem graph_to_solve (hk : 0 ≤ k) {N f : ℝ → FullGraph ν} {x : FullGraph ν}
    (h : w.GraphSolution q k N u x f) :
    Propagator.Solves (w.evolution s p hk).complexified.A
      (w.asEnergy s p k N) a t u ((graphEquiv s p).symm x) (fun r => (graphEquiv s p).symm (f r)) := by
  rw [w.graphSolution_iff s p] at h
  refine intertwine (B := (w.evolution s p hk).complexified.A)
    (graphEquiv s p).symm.toContinuousLinearMap ?_ h
  intro r _ y
  apply (graphEquiv s p).injective
  change graphEquiv s p ((graphEquiv s p).symm _) =
    graphEquiv s p ((w.evolution s p hk).complexified.A r ((graphEquiv s p).symm y))
  rw [ContinuousLinearEquiv.apply_symm_apply,w.graph_intertwine,
    ContinuousLinearEquiv.apply_symm_apply]

/-- The selected solution of the original integral graph equation.
All competing solutions in the minimum property solve this same
integral equation, including the a.e. absolute-integrability clause. -/
theorem selected_graph (hk : 0 ≤ k) (hat : a ≤ t)
    (hB : (w.evolution s p hk).Bounds M) {y : FullGraph ν}
    (hy : y ≠ 0) (hi : graphBracket s p y y = 0)
    (ht : (w.evolution s p hk).complexified.NonnegOnComplexPlane (unitI _) t
      ((graphEquiv s p).symm y))
    (z : ℂ) {N : ℝ → FullGraph ν} (hN : IntervalIntegrable N volume a t) :
    ∃ f : ℝ → FullGraph ν, w.GraphSolution q k N a (f a) f ∧ graphBracket s p y (f t) = z ∧
      (∀ g : ℝ → FullGraph ν, w.GraphSolution q k N a (g a) g →
        graphBracket s p y (g t) = z → ‖f a‖ ≤ ‖g a‖ ∧ (‖g a‖ ≤ ‖f a‖ → EqOn g f (Icc a t))) ∧
      ∀ r ∈ Icc a t, ‖f r‖ ≤ 6 * factor (δ/2) M * Real.sqrt (factor (δ/2) M) *
        (2 * ‖z‖ / ‖y‖ + ∫ u in a..t, |w.lam u*k| * ‖N u‖) := by
  let S := (w.evolution s p hk).complexified
  let I := unitI (Graph ν)
  let Y := (graphEquiv s p).symm y
  have hY : Y ≠ 0 := fun hz => hy ((graphEquiv s p).symm.injective
    (hz.trans (map_zero _).symm))
  have c : Compatible S I := (w.evolution s p hk).compatible
  have hF := w.asEnergy_integrable s p hat k hN
  let X := S.hSelected I Y z hF
  let f r := graphEquiv s p (X r)
  have hX : S.Orbit (w.asEnergy s p k N) X := S.hSelected_orbit I hat Y z hF
  have hx : X a = S.hInitial I Y z (w.asEnergy s p k N) := S.hSelected_initial I hat Y z hF
  refine ⟨f,w.solve_to_graph s p hk ⟨hX.1,rfl,hX.2⟩,?_,?_,?_⟩
  · unfold f graphBracket
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact c.terminal hat hY z hF
  · intro g hg hg'
    have hsol := w.graph_to_solve s p hk hg
    have hmin := c.minimum hat hY (X := fun r => (graphEquiv s p).symm (g r))
      ⟨hsol.1,hsol.2.2⟩ hF (z := z) hg'
    rw [← hx] at hmin
    have hs : 0 < Real.sqrt 2 := by positivity
    have hc : ‖g a‖ = Real.sqrt 2 * ‖(graphEquiv s p).symm (g a)‖ := by
      rw [← graphEquiv_norm s p,ContinuousLinearEquiv.apply_symm_apply]
    change ‖graphEquiv s p (X a)‖ ≤ ‖g a‖ ∧ (‖g a‖ ≤ ‖graphEquiv s p (X a)‖ → _)
    rw [graphEquiv_norm,hc]
    refine ⟨mul_le_mul_of_nonneg_left hmin.1 hs.le,?_⟩
    intro hga
    have he := hmin.2 (le_of_mul_le_mul_left hga hs)
    have he' : g a = f a := by
      rw [show f a = graphEquiv s p (X a) from rfl,← he,ContinuousLinearEquiv.apply_symm_apply]
    have hf : w.GraphSolution q k N a (f a) f :=
      w.solve_to_graph s p hk ⟨hX.1,rfl,hX.2⟩
    rw [he'] at hg
    exact solves_unique (w.graphField_continuousOn s p hk) (w.graphForcing_integrable hat k hN)
      (left_mem_Icc.mpr hat) ((w.graphSolution_iff s p k).mp hg)
      ((w.graphSolution_iff s p k).mp hf)
  · intro r hr
    have hb := c.selected_bound hB.complexified hY hi ht z hF hr
    unfold f
    rw [graphEquiv_norm,← w.graph_data s p k N y z,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)

end Schedule
end GsqgSingular.Hyperplane
