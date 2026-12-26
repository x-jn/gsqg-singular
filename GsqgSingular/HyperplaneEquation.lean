module

public import GsqgSingular.HyperplaneEquiv

@[expose] public section

/-!
# Evolution of the original complex graph

Conjugating two copies of the Hamiltonian system gives a bounded real
linear operator on graphs. Its representatives satisfy the original
integral formula for a.e. height, for every graph. This yields the
graph equation in L² with an arbitrary time-integrable source.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open MeasureTheory Set Filter GsqgSingular.Propagator
open Band (Scales Profile both parity graphRow graphAction)

variable {ν : Measure ℝ} {q k B R ε : ℝ}

theorem graph_action_add_I {u v f : ℝ → ℂ}
    (he : ∀ᵐ z ∂both ν, f z = u z + Complex.I * v z) {t : ℝ}
    (ht : f t = u t + Complex.I * v t)
    (hu : Integrable (graphRow q k u t) (both ν))
    (hv : Integrable (graphRow q k v t) (both ν)) (B : ℝ) :
    Integrable (graphRow q k f t) (both ν) ∧
      graphAction ν q k B f t = graphAction ν q k B u t +
        Complex.I * graphAction ν q k B v t := by
  have hr : graphRow q k f t =ᵐ[both ν]
      fun z => graphRow q k u t z + Complex.I * graphRow q k v t z := by
    filter_upwards [he] with z hz
    simp only [graphRow,hz]
    ring
  refine ⟨(hu.add (hv.const_mul Complex.I)).congr hr.symm,?_⟩
  rw [graphAction,graphAction,graphAction,integral_congr_ae hr,
    integral_add hu (hv.const_mul Complex.I),integral_const_mul,ht]
  ring

variable [IsProbabilityMeasure ν]

def graphOperator (s : Scales q R ε) (p : Profile ε ν) (k B : ℝ) :
    FullGraph ν →L[ℝ] FullGraph ν :=
  let ι := graphEquiv s p
  let A := atFrequency s p k B
  ι.toContinuousLinearMap.comp ((block A A).comp ι.symm.toContinuousLinearMap)

theorem graphOperator_apply (s : Scales q R ε) (p : Profile ε ν) (k B : ℝ)
    (X : Pair (Graph ν)) :
    graphOperator s p k B (graphEquiv s p X) =
      graphEquiv s p (block (atFrequency s p k B) (atFrequency s p k B) X) := by
  change graphEquiv s p (block _ _ ((graphEquiv s p).symm (graphEquiv s p X))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem graphOperator_ae (s : Scales q R ε) (p : Profile ε ν) (k B : ℝ)
    (f : FullGraph ν) :
    ∀ᵐ z ∂both ν, Integrable (graphRow q k f z) (both ν) ∧
      (graphOperator s p k B f) z = graphAction ν q k B f z := by
  obtain ⟨X,rfl⟩ := (graphEquiv s p).surjective f
  rw [graphOperator_apply]
  let A := atFrequency s p k B
  filter_upwards [pairGraph_ae s p X,pairGraph_ae s p (block A A X),
    graph_action s p k B X.fst,graph_action s p k B X.snd] with z he hf hx hy
  obtain ⟨hi,h⟩ := graph_action_add_I (pairGraph_ae s p X) he hx.1 hy.1 B
  rw [hx.2,hy.2] at h
  exact ⟨hi,hf.trans h.symm⟩

namespace Schedule

variable {a t δ r : ℝ} (w : Schedule a t δ)

def graphField (s : Scales q R ε) (p : Profile ε ν) (k r : ℝ) :=
  graphOperator s p (w.lam r * k) (w.shear r)

theorem graphField_continuousOn (s : Scales q R ε) (p : Profile ε ν) (hk : 0 ≤ k) :
    ContinuousOn (w.graphField s p k) (Icc a t) := by
  let ι := graphEquiv s p
  have hc := (w.evolution s p hk).contDouble
  exact (continuousOn_const (c := ι.toContinuousLinearMap)).clm_comp
    (hc.clm_comp (continuousOn_const (c := ι.symm.toContinuousLinearMap)))

def graphForcing (k : ℝ) (N : ℝ → FullGraph ν) (r : ℝ) :=
  (Complex.I * ((w.lam r * k : ℝ) : ℂ)) • N r

omit [IsProbabilityMeasure ν] in
theorem graphForcing_integrable (hat : a ≤ t) (k : ℝ) {N : ℝ → FullGraph ν}
    (hN : IntervalIntegrable N volume a t) :
    IntervalIntegrable (w.graphForcing k N) volume a t := by
  unfold graphForcing
  apply hN.continuousOn_smul
  rw [uIcc_of_le hat]
  exact continuousOn_const.mul
    (Complex.continuous_ofReal.comp_continuousOn (w.cont_lam.mul continuousOn_const))

omit [IsProbabilityMeasure ν] in
theorem graphForcing_norm (k : ℝ) (N : ℝ → FullGraph ν) (r : ℝ) :
    ‖w.graphForcing k N r‖ = |w.lam r * k| * ‖N r‖ := by
  rw [graphForcing,norm_smul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]

/-- This definition uses only the original integral kernel. The time
derivative is in the full graph L² space, with equality of representatives
for a.e. height. -/
def GraphSolution (q k : ℝ) (N : ℝ → FullGraph ν) (r : ℝ) (x : FullGraph ν)
    (f : ℝ → FullGraph ν) : Prop :=
  AbsolutelyContinuousOnInterval f a t ∧ f r = x ∧
  ∀ᵐ u, u ∈ Icc a t → ∃ D : FullGraph ν, HasDerivAt f D u ∧
    ∀ᵐ z ∂both ν, Integrable (graphRow q (w.lam u*k) (f u) z) (both ν) ∧
      D z = graphAction ν q (w.lam u*k) (w.shear u) (f u) z +
        Complex.I * ((w.lam u * k : ℝ) : ℂ) * (N u z)

theorem graph_rhs (s : Scales q R ε) (p : Profile ε ν) (k : ℝ)
    (N f : ℝ → FullGraph ν) (u : ℝ) :
    ∀ᵐ z ∂both ν, Integrable (graphRow q (w.lam u*k) (f u) z) (both ν) ∧
      (w.graphField s p k u (f u) + w.graphForcing k N u) z =
        graphAction ν q (w.lam u*k) (w.shear u) (f u) z +
          Complex.I * ((w.lam u * k : ℝ) : ℂ) * (N u z) := by
  filter_upwards [Lp.coeFn_add (w.graphField s p k u (f u)) (w.graphForcing k N u),
    graphOperator_ae s p (w.lam u*k) (w.shear u) (f u),
    Lp.coeFn_smul (Complex.I * ((w.lam u * k : ℝ) : ℂ)) (N u)] with z ha hg he
  refine ⟨hg.1,?_⟩
  rw [ha,Pi.add_apply,graphField,hg.2,graphForcing,he,Pi.smul_apply,smul_eq_mul]

theorem graphSolution_iff (s : Scales q R ε) (p : Profile ε ν) (k : ℝ)
    {N f : ℝ → FullGraph ν} {x : FullGraph ν} :
    w.GraphSolution q k N r x f ↔
      Propagator.Solves (w.graphField s p k) (w.graphForcing k N) a t r x f := by
  constructor
  · rintro ⟨hc,hr,h⟩
    refine ⟨hc,hr,?_⟩
    filter_upwards [h] with u hu hu'
    obtain ⟨D,hD,he⟩ := hu hu'
    have hd : D = w.graphField s p k u (f u) + w.graphForcing k N u := by
      apply Lp.ext
      filter_upwards [he,w.graph_rhs s p k N f u] with z hz hz'
      exact hz.2.trans hz'.2.symm
    exact hd ▸ hD
  · rintro ⟨hc,hr,h⟩
    refine ⟨hc,hr,?_⟩
    filter_upwards [h] with u hu hu'
    exact ⟨_,hu hu',w.graph_rhs s p k N f u⟩

/-- The full complex graph initial or terminal value problem, including
the zero frequency. -/
theorem graph_ivp (s : Scales q R ε) (p : Profile ε ν) (hk : 0 ≤ k)
    {N : ℝ → FullGraph ν} (hN : IntervalIntegrable N volume a t)
    (hr : r ∈ Icc a t) (x : FullGraph ν) :
    ∃ f, w.GraphSolution q k N r x f ∧
      ∀ g, w.GraphSolution q k N r x g → EqOn f g (Icc a t) := by
  obtain ⟨f,hf,huniq⟩ := strong_exists_unique (w.graphField_continuousOn s p hk)
    (w.graphForcing_integrable (hr.1.trans hr.2) k hN) hr x
  exact ⟨f,(w.graphSolution_iff s p k).mpr hf,
    fun _ hg => huniq _ ((w.graphSolution_iff s p k).mp hg)⟩

end Schedule
end GsqgSingular.Hyperplane
