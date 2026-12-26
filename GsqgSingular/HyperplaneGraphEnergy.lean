module

public import GsqgSingular.HyperplaneHamiltonian
public import GsqgSingular.HyperplaneFullHigh

@[expose] public section

/-!
# Energy and transported brackets for arbitrary graph coefficients

All hypotheses and conclusions here are in the full L² graph space.
The formula for the energy derivative uses the half-normalized
energy of the paper and the unnormalized graph inner product.
-/

noncomputable section
namespace GsqgSingular.Hyperplane.Schedule

open Set MeasureTheory Filter GsqgSingular.Propagator
open Band (Scales Profile)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
variable {q R ε a t δ k M r u : ℝ}
variable (w : Schedule a t δ) (s : Scales q R ε) (p : Profile ε ν)
variable (hk : 0 ≤ k) {N X Y : ℝ → FullGraph ν}

def formAt (k r : ℝ) := graphForm s p (w.lam r*k) (w.shear r)

structure GraphBounds (k M : ℝ) : Prop where
  pos : 0 < δ
  one : 1 ≤ M
  normA : ∀ r ∈ Icc a t, ‖w.graphField s p k r‖ ≤ M
  normH : ∀ r ∈ Icc a t, ‖graphHamiltonian s p (w.lam r*k) (w.shear r)‖ ≤ M

theorem graphBounds_iff (M : ℝ) :
    w.GraphBounds s p k M ↔ (w.evolution s p hk).Bounds M := by
  constructor
  · intro h
    refine ⟨half_pos h.pos,h.one,?_,?_⟩
    · intro r hr
      have he := h.normA r hr
      rw [graphField,graphOperator_norm] at he
      exact he
    · intro r hr
      have he := h.normH r hr
      rw [graphHamiltonian_norm] at he
      exact he
  intro h
  refine ⟨by linarith only [h.pos],h.one,?_,?_⟩
  · intro r hr
    rw [graphField,graphOperator_norm]
    exact h.normA r hr
  · intro r hr
    rw [graphHamiltonian_norm]
    exact h.normH r hr

theorem graphPlane_iff (u : ℝ) (y : FullGraph ν) :
    (∀ f, graphBracket s p y f = 0 → 0 ≤ w.formAt s p k u f) ↔
      (w.evolution s p hk).complexified.NonnegOnComplexPlane (unitI _) u
        ((graphEquiv s p).symm y) := by
  constructor
  · intro h x hx
    have he : graphBracket s p y (graphEquiv s p x) = 0 := by
      rw [graphBracket,ContinuousLinearEquiv.symm_apply_apply]
      exact hx
    have hb := h _ he
    rw [formAt,graphForm_eq,ContinuousLinearEquiv.symm_apply_apply] at hb
    exact hb
  intro h f hf
  rw [formAt,graphForm_eq]
  exact h _ hf

include hk in
theorem graph_monotonicity_ae (hat : a ≤ t) (hY : w.GraphSolution q k 0 t (Y t) Y)
    (hX : w.GraphSolution q k N a (X a) X) (hN : IntervalIntegrable N volume a t) :
    ∀ᵐ r, r ∈ Icc a t →
      HasDerivAt (fun u => graphBracket s p (Y u) (X u))
        (graphBracket s p (Y r) (w.graphForcing k N r)) r ∧
      ∃ d : ℝ, HasDerivAt (fun u => w.formAt s p k u (X u)) d r ∧
        d ≤ -(δ/2) * (‖X r‖ ^ 2 / 2) +
          (inner ℂ (graphHamiltonian s p (w.lam r*k) (w.shear r) (X r))
            (w.graphForcing k N r)).re := by
  let S := w.evolution s p hk
  have hy := w.graph_homogeneous s p hk hY
  have h := w.graph_to_solve s p hk hX
  have hx : S.complexified.Orbit (w.asEnergy s p k N)
      (fun r => (graphEquiv s p).symm (X r)) := ⟨h.1,h.2.2⟩
  filter_upwards [S.compatible.monotonicity_ae hat hy hx
    (w.asEnergy_integrable s p hat k hN)] with r hr hr'
  obtain ⟨hb,d,he,hd⟩ := hr hr'
  refine ⟨hb,d,?_,?_⟩
  · simp only [formAt,graphForm_eq]
    exact he
  rw [← energy_norm_sq s p,graphHamiltonian_pairing]
  exact hd

def graphNormal (y : FullGraph ν) (r : ℝ) :=
  flow (w.graphField_continuousOn s p hk) t r y

theorem graphNormal_solution (hat : a ≤ t) (y : FullGraph ν) :
    w.GraphSolution q k 0 t y (w.graphNormal s p hk y) := by
  rw [w.graphSolution_iff s p]
  have hz : w.graphForcing k (0 : ℝ → FullGraph ν) = 0 := by
    funext r
    simp only [graphForcing,Pi.zero_apply,smul_zero]
  rw [hz]
  exact flow_solves (w.graphField_continuousOn s p hk) (right_mem_Icc.mpr hat) y

theorem graphFlow_pull (hr : r ∈ Icc a t) (hu : u ∈ Icc a t) (x : FullGraph ν) :
    (graphEquiv s p).symm (flow (w.graphField_continuousOn s p hk) r u x) =
      flow (w.evolution s p hk).complexified.contA r u ((graphEquiv s p).symm x) := by
  let S := w.evolution s p hk
  have he := transfer_flow S.complexified.contA (w.graphField_continuousOn s p hk)
    (graphEquiv s p).toContinuousLinearMap (fun v _ => w.graph_intertwine s p hk v)
    hr hu ((graphEquiv s p).symm x)
  change flow (w.graphField_continuousOn s p hk) r u (graphEquiv s p ((graphEquiv s p).symm x)) =
    graphEquiv s p _ at he
  rw [ContinuousLinearEquiv.apply_symm_apply] at he
  rw [he,ContinuousLinearEquiv.symm_apply_apply]

theorem graphNormal_pull (hr : r ∈ Icc a t) (y : FullGraph ν) :
    (graphEquiv s p).symm (w.graphNormal s p hk y r) =
      (w.evolution s p hk).complexified.auxiliary ((graphEquiv s p).symm y) r :=
  w.graphFlow_pull s p hk (right_mem_Icc.mpr (hr.1.trans hr.2)) hr y

/-- Homogeneous transport in the actual graph space. The width
and the length of the interval do not occur in the loss factor. -/
theorem graph_hyperplane (hB : w.GraphBounds s p k M) {y : FullGraph ν}
    (hi : graphBracket s p y y = 0)
    (ht : ∀ f, graphBracket s p y f = 0 → 0 ≤ w.formAt s p k t f) (hr : r ∈ Icc a t) :
    let Y := w.graphNormal s p hk y
    (∀ f, graphBracket s p (Y r) f = 0 → 0 ≤ w.formAt s p k r f) ∧
      ∀ u ∈ Icc r t, (∀ f, graphBracket s p (Y r) f = 0 →
        ‖flow (w.graphField_continuousOn s p hk) r u f‖ ≤
          Real.sqrt (factor (δ/2) M) * ‖f‖) ∧
        ‖Y u‖ ≤ Real.sqrt (factor (δ/2) M) * ‖Y r‖ := by
  intro Y
  let S := w.evolution s p hk
  have h := S.compatible.hyperplane ((w.graphBounds_iff s p hk M).mp hB).complexified
    hi ((w.graphPlane_iff s p hk t y).mp ht) hr
  constructor
  · apply (w.graphPlane_iff s p hk r (Y r)).mpr
    unfold Y
    rw [w.graphNormal_pull s p hk hr]
    exact h.1
  intro u hu
  have hu' := Icc_subset_Icc_left hr.1 hu
  obtain ⟨hf,hy⟩ := h.2 u hu
  have hs : 0 < (Real.sqrt 2)⁻¹ := by positivity
  constructor
  · intro f he
    unfold Y graphBracket at he
    rw [w.graphNormal_pull s p hk hr] at he
    have hb := hf ((graphEquiv s p).symm f) he
    rw [← w.graphFlow_pull s p hk hr hu',graphEquiv_symm_norm,graphEquiv_symm_norm,
      mul_left_comm (Real.sqrt _)] at hb
    exact le_of_mul_le_mul_left hb hs
  rw [← w.graphNormal_pull s p hk hu',← w.graphNormal_pull s p hk hr,
    graphEquiv_symm_norm,graphEquiv_symm_norm,mul_left_comm (Real.sqrt _)] at hy
  exact le_of_mul_le_mul_left hy hs

end GsqgSingular.Hyperplane.Schedule
