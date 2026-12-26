module

public import GsqgSingular.HyperplaneResolvent

@[expose] public section

/-!
# Reality and reflection for the homological equation

Conjugation reverses the Fourier index. A potential source that is
conjugate-even under vertical reflection produces a displacement that
is conjugate-odd. Both conclusions hold for arbitrary representatives
in L². The sign in the second statement comes from the multiplier iκ.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open MeasureTheory Filter
open scoped ComplexConjugate RealInnerProductSpace
open Band (Scales Profile Space graphAction graphRow both)

variable {ν : Measure ℝ} {q R ε k ζ B l μ n j : ℝ} {f g F : ℝ → ℂ}

def reflectGraph (f : ℝ → ℂ) (z : ℝ) := -conj (f (-z))

theorem reflectGraph_memLp (hf : MemLp f 2 (both ν)) :
    MemLp (reflectGraph f) 2 (both ν) := by
  have h : MeasurePreserving (MeasurableEquiv.neg ℝ) (both ν) (both ν) :=
    ⟨(MeasurableEquiv.neg ℝ).measurable,Band.both_reflect ν⟩
  exact (hf.comp_measurePreserving h).star.neg

theorem action_conj (ν : Measure ℝ) (q k B : ℝ) (f : ℝ → ℂ) (z : ℝ)
    (hi : Integrable (graphRow q k f z) (both ν)) :
    Integrable (graphRow q (-k) (fun t => conj (f t)) z) (both ν) ∧
    graphAction ν q (-k) B (fun t => conj (f t)) z = conj (graphAction ν q k B f z) := by
  have he : graphRow q (-k) (fun t => conj (f t)) z =
      fun t => conj (graphRow q k f z t) := by
    funext t
    rw [graphRow_neg_frequency]
    simp only [graphRow,map_mul,Complex.conj_ofReal]
  constructor
  · rw [he,← memLp_one_iff_integrable]
    rw [← memLp_one_iff_integrable] at hi
    exact hi.star
  · simp only [graphAction,he,integral_conj,map_mul,map_sub,Complex.conj_I,Complex.conj_ofReal,
      Complex.ofReal_neg]
    ring

theorem action_reflectGraph (ν : Measure ℝ) (q k B : ℝ) (f : ℝ → ℂ) (z : ℝ)
    (hi : Integrable (graphRow q k f (-z)) (both ν)) :
    Integrable (graphRow q k (reflectGraph f) z) (both ν) ∧
    graphAction ν q k B (reflectGraph f) z = -conj (graphAction ν q k B f (-z)) := by
  have he : ∀ t, graphRow q k (reflectGraph f) z (-t) = conj (graphRow q k f (-z) t) := by
    intro t
    rw [graphRow,graphRow,show -z - t = -(z - -t) by ring,abs_neg]
    simp [reflectGraph,Real.sign_neg]
  constructor
  · rw [← Band.both_reflect ν,integrable_map_equiv,← memLp_one_iff_integrable]
    rw [← memLp_one_iff_integrable] at hi
    exact hi.star.ae_eq (Eventually.of_forall fun t => (he t).symm)
  · have hi' : (∫ t, graphRow q k (reflectGraph f) z t ∂both ν) =
        conj (∫ t, graphRow q k f (-z) t ∂both ν) := by
      rw [← integral_conj,← Band.both_reflect ν,integral_map_equiv,Band.both_reflect ν]
      exact integral_congr_ae (Eventually.of_forall he)
    simp only [graphAction,hi',Band.U_odd,reflectGraph,map_mul,map_sub,Complex.conj_I,
      Complex.conj_ofReal]
    push_cast
    ring

theorem ResolventEquation.conjugate (h : ResolventEquation ν q k ζ g f) :
    ResolventEquation ν q (-k) ζ (fun z => conj (g z)) (fun z => conj (f z)) := by
  filter_upwards [h] with z hz
  have he := action_conj ν q k 0 f z hz.1
  refine ⟨he.1,?_⟩
  rw [he.2,← hz.2,map_sub,map_mul,Complex.conj_ofReal]

theorem ResolventEquation.reflect (h : ResolventEquation ν q k ζ g f) :
    ResolventEquation ν q k ζ (reflectGraph g) (reflectGraph f) := by
  have hh : ∀ᵐ z ∂both ν, Integrable (graphRow q k f (-z)) (both ν) ∧
      (ζ:ℂ) * f (-z) - graphAction ν q k 0 f (-z) = g (-z) := by
    have hm : ∀ᵐ z ∂(both ν).map (MeasurableEquiv.neg ℝ),
        Integrable (graphRow q k f z) (both ν) ∧
          (ζ:ℂ) * f z - graphAction ν q k 0 f z = g z := by
      rw [Band.both_reflect]
      exact h
    exact (MeasurableEquiv.neg ℝ).measurableEmbedding.ae_map_iff.mp hm
  filter_upwards [hh] with z hz
  have he := action_reflectGraph ν q k 0 f z hz.1
  refine ⟨he.1,?_⟩
  rw [he.2,reflectGraph,reflectGraph,← hz.2,map_sub,map_mul,Complex.conj_ofReal]
  ring

theorem HarmonicEquation.conjugate (h : HarmonicEquation ν q l μ n j F f) :
    HarmonicEquation ν q l μ n (-j) (fun z => conj (F z)) (fun z => conj (f z)) := by
  unfold HarmonicEquation at *
  rw [mul_neg]
  apply h.conjugate.congr _ .rfl
  filter_upwards with z
  simp only [map_mul,Complex.conj_I,Complex.ofReal_neg,Complex.conj_ofReal]
  ring

theorem HarmonicEquation.reflect (h : HarmonicEquation ν q l μ n j F f) :
    HarmonicEquation ν q l μ n j (fun z => conj (F (-z))) (reflectGraph f) := by
  unfold HarmonicEquation at *
  apply h.reflect.congr _ .rfl
  filter_upwards with z
  simp only [reflectGraph,map_mul,Complex.conj_I,Complex.conj_ofReal]
  ring

variable [IsProbabilityMeasure ν] {x y : Space ν}

theorem harmonic_reflection (s : Scales q R ε) (p : Profile ε ν) (v : Tuned ν q R μ l)
    (hx : ⟪Band.e ν,x⟫ = 1) (hm : Band.Mode ν q l 0 μ x y)
    (hn : 2 ≤ n) (hj : |j| = 1 ∨ 2 ≤ |j|)
    (hF : MemLp F 2 (both ν)) (hf : MemLp f 2 (both ν))
    (h : HarmonicEquation ν q l μ n j F f) (hs : ∀ᵐ z ∂both ν, F z = conj (F (-z))) :
    ∀ᵐ z ∂both ν, f z = -conj (f (-z)) := by
  have hr := h.reflect
  unfold HarmonicEquation at h hr
  refine graph_resolvent_unique s p v hx hm hn hj (hF.const_mul _) hf (reflectGraph_memLp hf) h
    (hr.congr ?_ .rfl)
  filter_upwards [hs] with z hz
  exact congrArg (fun u => Complex.I * ((l*j : ℝ):ℂ) * u) hz

theorem harmonic_reality (s : Scales q R ε) (p : Profile ε ν) (v : Tuned ν q R μ l)
    (hx : ⟪Band.e ν,x⟫ = 1) (hm : Band.Mode ν q l 0 μ x y)
    (hn : 2 ≤ n) (hj : |j| = 1 ∨ 2 ≤ |j|)
    (hF : MemLp F 2 (both ν)) (hf : MemLp f 2 (both ν)) (hg : MemLp g 2 (both ν))
    (h : HarmonicEquation ν q l μ n j F f)
    (h' : HarmonicEquation ν q l μ n (-j) (fun z => conj (F z)) g) :
    ∀ᵐ z ∂both ν, g z = conj (f z) := by
  have H := h.conjugate
  unfold HarmonicEquation at H h'
  exact graph_resolvent_unique s p v hx hm hn (j := -j) (by rwa [abs_neg])
    (hF.star.const_mul _) hg hf.star h' H

end GsqgSingular.Hyperplane
