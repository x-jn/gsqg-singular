/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandGraph

@[expose] public section

/-!
# Recovering the original graph eigenvalue equation

The two signed rows are integrated separately. Their sum recovers the
even and odd kernels on the positive strip. Reflection gives the equation
on the second strip with the same positive growth rate.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ComplexConjugate
namespace GsqgSingular.Band

def DirectMode (ν : Measure ℝ) (q k B a : ℝ) (x y : Space ν) : Prop :=
  ∀ᵐ z ∂ν,
    Integrable (fun w => kernel q k 0 (z,w) * y w) ν ∧
    Integrable (fun w => kernel q k 2 (z,w) * x w) ν ∧
    (U ν q z + B*z) * y z - T ν q k 0 y z = a * x z ∧
    (U ν q z + B*z) * x z - T ν q k 2 x z = -a * y z

theorem Mode.direct {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {q R ε k B a : ℝ} {x y : Space ν} (hm : Mode ν q k B a x y)
    (s : Scales q R ε) (p : Profile ε ν) : DirectMode ν q k B a x y := by
  obtain ⟨hy,hx⟩ := hm.kernel_equations s p
  filter_upwards [hy,hx,action_split s p (Lp.memLp y) k B 0,
    action_split s p (Lp.memLp x) k B 2] with z hy' hx' hy'' hx''
  exact ⟨hy''.1,hx''.1,hy''.2.symm.trans hy',hx''.2.symm.trans hx'⟩

variable {ν : Measure ℝ} {q R ε k B a : ℝ} {x y : Space ν}

theorem graphRow_pair (q k : ℝ) (x y : Space ν) {t z : ℝ} (ht : 0 < t) (hz : 0 < z) :
    graphRow q k (parity x y) t z + graphRow q k (parity x y) t (-z) =
      ((kernel q k 2 (t,z) * x z : ℝ) : ℂ) +
        Complex.I * ((kernel q k 0 (t,z) * y z : ℝ) : ℂ) := by
  simp only [graphRow,parity_neg,parity_pos x y hz,Real.sign_neg,Real.sign_of_pos hz,
    sub_neg_eq_add,abs_of_pos (add_pos ht hz),kernel,GsqgSingular.Band.a,r,
    map_add,map_mul,Complex.conj_I,Complex.conj_ofReal]
  push_cast
  ring

variable [IsProbabilityMeasure ν]

theorem graphRow_reflected_integrable (s : Scales q R ε) (p : Profile ε ν)
    (k : ℝ) (x y : Space ν) {t : ℝ} (ht : t ∈ I ε) :
    Integrable (fun z => graphRow q k (parity x y) t (-z)) ν := by
  have hi : MemLp (fun z => parity x y (-z)) 2 ν :=
    (MeasurableEquiv.neg ℝ).memLp_map_measure_iff.mp
      (memLp_add_measure.mp (parity_memLp s p x y)).2
  have hm : Measurable (fun z : ℝ => -(G q k (t+z) : ℂ)) := by
    have h := G_measurable s.exponent k
    fun_prop
  have hb : ∀ᵐ z ∂ν, ‖-(G q k (t+z) : ℂ)‖ ≤ d q := by
    filter_upwards [p.strip] with z hz
    have hr : 1 ≤ t+z := (s.geom (w := (t,z)) ⟨ht,hz⟩).2.2.1
    have hr' := zero_lt_one.trans_le hr
    rw [norm_neg,Complex.norm_real,Real.norm_of_nonneg (G_nonneg s.exponent k hr')]
    exact (G_le_base s.exponent k hr').trans (base_upper s.exponent hr)
  refine ((hi.integrable (by norm_num)).bdd_mul hm.aestronglyMeasurable hb).congr ?_
  filter_upwards [p.strip] with z hz
  have hz' : 0 < z := by linarith [(s.point hz).1]
  have hr : 0 < t+z := by linarith [(s.point ht).1]
  simp [graphRow,Real.sign_neg,Real.sign_of_pos hz',abs_of_pos hr]

theorem graphRow_integral (s : Scales q R ε) (p : Profile ε ν)
    {t : ℝ} (ht : t ∈ I ε) (hx : Integrable (fun z => kernel q k 2 (t,z) * x z) ν)
    (hy : Integrable (fun z => kernel q k 0 (t,z) * y z) ν) :
    Integrable (graphRow q k (parity x y) t) (both ν) ∧
      (∫ z, graphRow q k (parity x y) t z ∂both ν) =
        (T ν q k 2 x t : ℂ) + Complex.I * (T ν q k 0 y t : ℂ) := by
  let F := graphRow q k (parity x y) t
  have he : (fun z => F z + F (-z)) =ᵐ[ν]
      fun z => ((kernel q k 2 (t,z) * x z : ℝ) : ℂ) +
        Complex.I * ((kernel q k 0 (t,z) * y z : ℝ) : ℂ) := by
    filter_upwards [p.strip] with z hz
    exact graphRow_pair q k x y (by linarith [(s.point ht).1]) (by linarith [(s.point hz).1])
  have h₁ : Integrable (fun z => ((kernel q k 2 (t,z) * x z : ℝ) : ℂ)) ν :=
    hx.ofReal (𝕜 := ℂ)
  have h₂ : Integrable (fun z => Complex.I * ((kernel q k 0 (t,z) * y z : ℝ) : ℂ)) ν :=
    (hy.ofReal (𝕜 := ℂ)).const_mul Complex.I
  have hneg := graphRow_reflected_integrable s p k x y ht
  have hpos : Integrable F ν := by
    refine (((h₁.add h₂).congr he.symm).sub hneg).congr (Eventually.of_forall fun z => ?_)
    exact add_sub_cancel_right (F z) (F (-z))
  have href : Integrable F (ν.map (MeasurableEquiv.neg ℝ)) :=
    (integrable_map_equiv _ _).mpr hneg
  refine ⟨hpos.add_measure href,?_⟩
  rw [both,integral_add_measure hpos href,integral_map_equiv]
  change (∫ z, F z ∂ν) + (∫ z, F (-z) ∂ν) = _
  rw [← integral_add hpos hneg,integral_congr_ae he,integral_add h₁ h₂,
    integral_const_mul,integral_complex_ofReal,integral_complex_ofReal]
  rfl

theorem DirectMode.graph (hd : DirectMode ν q k B a x y) (s : Scales q R ε)
    (p : Profile ε ν) (hx : x ≠ 0) : GraphMode ν q k B a (parity x y) := by
  refine ⟨parity_memLp s p x y,parity_ne_zero s p hx y,?_⟩
  have h : ∀ᵐ t ∂ν, Integrable (graphRow q k (parity x y) t) (both ν) ∧
      graphAction ν q k B (parity x y) t = ((k*a : ℝ) : ℂ) * parity x y t := by
    filter_upwards [p.strip,hd] with t ht hm
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hm
    obtain ⟨hi,he⟩ := graphRow_integral s p ht h₂ h₁
    refine ⟨hi,?_⟩
    rw [graphAction,he,parity_pos x y (by linarith [(s.point ht).1]),
      show T ν q k 0 y t = (U ν q t+B*t) * y t - a * x t by linarith,
      show T ν q k 2 x t = (U ν q t+B*t) * x t + a * y t by linarith]
    push_cast
    linear_combination -(k:ℂ) * (a:ℂ) * (x t:ℂ) * Complex.I_sq
  refine ae_add_measure_iff.mpr ⟨h,(MeasurableEquiv.neg ℝ).measurableEmbedding.ae_map_iff.mpr ?_⟩
  filter_upwards [h] with t ht
  obtain ⟨hi,he⟩ := graph_reflect q k B x y t ht.1
  refine ⟨hi,he.trans ?_⟩
  rw [ht.2,map_mul,Complex.conj_ofReal]
  change _ = _ * parity x y (-t)
  rw [parity_neg,mul_neg]

theorem Mode.graph (hm : Mode ν q k B a x y) (s : Scales q R ε)
    (p : Profile ε ν) (hx : x ≠ 0) : GraphMode ν q k B a (parity x y) :=
  (hm.direct s p).graph s p hx

end GsqgSingular.Band
