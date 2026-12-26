/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandShear
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-!
# The full complex displacement on both strips

The measure on the line is the positive profile measure plus its reflection.
The sign of the strip is included in the integrand. We use the graph
coordinates of Silvestre and the even and odd components of Xu.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ComplexConjugate
namespace GsqgSingular.Band

variable {ν : Measure ℝ} {q R ε k B a : ℝ} {x y : Space ν}

def both (ν : Measure ℝ) : Measure ℝ :=
  ν + ν.map (MeasurableEquiv.neg ℝ)

def parity (x y : Space ν) (z : ℝ) : ℂ :=
  (Real.sign z : ℂ) * (x |z| : ℂ) + Complex.I * (y |z| : ℂ)

def graphRow (q k : ℝ) (f : ℝ → ℂ) (t z : ℝ) : ℂ :=
  (G q k |t-z| : ℂ) * (Real.sign z : ℂ) * f z

def graphAction (ν : Measure ℝ) (q k B : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  Complex.I * (k : ℂ) * ((∫ z, graphRow q k f t z ∂both ν) -
    ((U ν q t + B*t : ℝ) : ℂ) * f t)

def GraphMode (ν : Measure ℝ) (q k B a : ℝ) (f : ℝ → ℂ) : Prop :=
  MemLp f 2 (both ν) ∧ ¬ (f =ᵐ[both ν] 0) ∧
  ∀ᵐ t ∂both ν, Integrable (graphRow q k f t) (both ν) ∧
    graphAction ν q k B f t = ((k*a : ℝ) : ℂ) * f t

theorem both_reflect (ν : Measure ℝ) : (both ν).map (MeasurableEquiv.neg ℝ) = both ν := by
  let e := MeasurableEquiv.neg ℝ
  have he : e ∘ e = id := by
    funext t
    exact neg_neg t
  unfold both
  rw [Measure.map_add _ _ e.measurable,Measure.map_map e.measurable e.measurable,
    he,Measure.map_id,add_comm]

theorem parity_pos (x y : Space ν) {z : ℝ} (hz : 0 < z) :
    parity x y z = (x z : ℂ) + Complex.I * (y z : ℂ) := by
  simp [parity,Real.sign_of_pos hz,abs_of_pos hz]

theorem parity_neg (x y : Space ν) (z : ℝ) :
    parity x y (-z) = -conj (parity x y z) := by
  simp [parity,Real.sign_neg]
  ring

theorem graphRow_neg (q k : ℝ) (x y : Space ν) (t z : ℝ) :
    graphRow q k (parity x y) (-t) (-z) = conj (graphRow q k (parity x y) t z) := by
  rw [graphRow,graphRow,show -t - -z = -(t-z) by ring,abs_neg]
  simp [parity_neg,Real.sign_neg]

theorem parity_memLp (s : Scales q R ε) (p : Profile ε ν) (x y : Space ν) :
    MemLp (parity x y) 2 (both ν) := by
  have hp : MemLp (parity x y) 2 ν := by
    have hx := (Lp.memLp x).ofReal (K := ℂ)
    have hy := (Lp.memLp y).ofReal (K := ℂ)
    refine (hx.add (hy.const_mul Complex.I)).ae_eq ?_
    filter_upwards [p.strip] with z hz
    exact (parity_pos x y (by linarith [(s.point hz).1] : 0 < z)).symm
  refine hp.add_measure ((MeasurableEquiv.neg ℝ).memLp_map_measure_iff.mpr ?_)
  exact hp.star.neg.ae_eq (Eventually.of_forall fun z => (parity_neg x y z).symm)

theorem parity_ne_zero (s : Scales q R ε) (p : Profile ε ν) (hx : x ≠ 0) (y : Space ν) :
    ¬ parity x y =ᵐ[both ν] 0 := by
  intro h
  have h' : parity x y =ᵐ[ν] 0 := (ae_add_measure_iff.mp h).1
  apply hx
  apply Lp.ext
  filter_upwards [p.strip,h',Lp.coeFn_zero ℝ 2 ν] with z hz he hz₀
  rw [hz₀]
  rw [parity_pos x y (by linarith [(s.point hz).1])] at he
  simpa using congrArg Complex.re he

theorem graph_reflect (q k B : ℝ) (x y : Space ν) (t : ℝ)
    (ht : Integrable (graphRow q k (parity x y) t) (both ν)) :
    Integrable (graphRow q k (parity x y) (-t)) (both ν) ∧
    graphAction ν q k B (parity x y) (-t) = -conj (graphAction ν q k B (parity x y) t) := by
  constructor
  · rw [← both_reflect ν,integrable_map_equiv,← memLp_one_iff_integrable]
    rw [← memLp_one_iff_integrable] at ht
    exact ht.star.ae_eq (Eventually.of_forall fun z => (graphRow_neg q k x y t z).symm)
  · have he : (∫ z, graphRow q k (parity x y) (-t) z ∂both ν) =
        conj (∫ z, graphRow q k (parity x y) t z ∂both ν) := by
      rw [← integral_conj,← both_reflect ν,integral_map_equiv, both_reflect ν]
      exact integral_congr_ae (Eventually.of_forall fun z => graphRow_neg q k x y t z)
    simp only [graphAction,he,U_odd,parity_neg,map_mul,map_sub,Complex.conj_I,Complex.conj_ofReal]
    push_cast
    ring

end GsqgSingular.Band
