/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothGainLocal

@[expose] public section

/-!
# Folding the two signed graph rows onto the upper interval

The sign d=1 gives the sum kernel, and d=-1 the difference kernel.
A graph with upper value f and lower value -d f has convolution
with lower value d times the upper one. In particular, the sign
flips at every step where the coefficient is even.
-/

noncomputable section
open Set MeasureTheory Filter Real
open scoped InnerProductSpace
namespace GsqgSingular.Band
open Hyperplane

variable {ν : Measure ℝ} {ε q R k d : ℝ} {F f : ℝ → ℂ}

def Paired (ν : Measure ℝ) (d : ℝ) (F f : ℝ → ℂ) : Prop :=
  ∀ᵐ z ∂ν, F z = f z ∧ F (-z) = -(d:ℂ) * f z

def signedRow (q k d : ℝ) (f : ℝ → ℂ) (t z : ℝ) :=
  (kernel q k (1+d) (t,z):ℂ) * f z

theorem fold_graph (s : Scales q R ε) (p : Profile ε ν) (hd : |d| = 1)
    (f : Lp ℂ 2 ν) : ∃ F : FullGraph ν, Paired ν d F f ∧ ‖F‖ ≤ 2*‖f‖ := by
  let g := fun z : ℝ => if 0 < z then f z else -(d:ℂ) * f (-z)
  have hg : Paired ν d g f := by
    filter_upwards [p.strip] with z hz
    have hp : 0 < z := by linarith [(s.point hz).1]
    simp [g,hp,not_lt.mpr (neg_nonpos.mpr hp.le)]
  have hi : MemLp g 2 (both ν) := by
    refine ((Lp.memLp f).ae_eq (hg.mono fun z hz => hz.1.symm)).add_measure
      ((MeasurableEquiv.neg ℝ).memLp_map_measure_iff.mpr ?_)
    exact ((Lp.memLp f).const_mul (-(d:ℂ))).ae_eq (hg.mono fun z hz => hz.2.symm)
  let F := hi.toLp g
  obtain ⟨h₁,h₂⟩ := ae_add_measure_iff.mp hi.coeFn_toLp
  have he : Paired ν d F f := by
    filter_upwards [hg,h₁,(MeasurableEquiv.neg ℝ).measurableEmbedding.ae_map_iff.mp h₂]
      with z hz hu hv
    exact ⟨hu.trans hz.1,hv.trans hz.2⟩
  have hn {μ : Measure ℝ} (v : Lp ℂ 2 μ) : (∫ z, ‖v z‖^2 ∂μ) = ‖v‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  have hs : ‖F‖^2 = ‖f‖^2 + ‖f‖^2 := by
    have hi' : Integrable (fun z => ‖F z‖^2) (ν + ν.map (MeasurableEquiv.neg ℝ)) :=
      (Lp.memLp F).norm.integrable_sq
    obtain ⟨ha,hb⟩ := integrable_add_measure.mp hi'
    rw [← hn F,← hn f]
    change (∫ z, ‖F z‖^2 ∂(ν + ν.map (MeasurableEquiv.neg ℝ))) = _
    rw [integral_add_measure ha hb,integral_map_equiv]
    refine congrArg₂ (· + ·) (integral_congr_ae ?_) (integral_congr_ae ?_)
    · exact he.mono fun z hz => by
        change ‖F z‖^2 = ‖f z‖^2
        rw [hz.1]
    exact he.mono fun z hz => by
      change ‖F (-z)‖^2 = ‖f z‖^2
      rw [hz.2,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,hd,one_mul]
  exact ⟨F,he,(sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    (by nlinarith only [hs,sq_nonneg ‖f‖])⟩

theorem Paired.integral (he : Paired ν d F f)
    (s : Scales q R ε) (p : Profile ε ν)
    {t : ℝ} (ht : t ∈ I ε) (hi : Integrable (graphRow q k F t) (both ν)) :
    Integrable (signedRow q k d f t) ν ∧
      (∫ z, graphRow q k F t z ∂both ν) = ∫ z, signedRow q k d f t z ∂ν := by
  have hr : (fun z => graphRow q k F t z + graphRow q k F t (-z)) =ᵐ[ν]
      signedRow q k d f t := by
    filter_upwards [he,p.strip] with z hz hz'
    have hp : 0 < z := by linarith [(s.point hz').1]
    have hp' : 0 < t+z := by linarith [(s.point ht).1]
    simp only [graphRow,signedRow,kernel,Band.a,r,hz.1,hz.2,Real.sign_neg,Real.sign_of_pos hp,
      sub_neg_eq_add,abs_of_pos hp']
    push_cast
    ring
  obtain ⟨ha,hb⟩ := integrable_add_measure.mp hi
  have hc : Integrable (fun z => graphRow q k F t (-z)) ν :=
    (integrable_map_equiv _ _).mp hb
  refine ⟨(ha.add hc).congr hr,?_⟩
  rw [both,integral_add_measure ha hb,integral_map_equiv]
  change (∫ z, graphRow q k F t z ∂ν) + (∫ z, graphRow q k F t (-z) ∂ν) = _
  rw [← integral_add ha hc,integral_congr_ae hr]

theorem Paired.reflection (he : Paired ν d F f) (hd : |d| = 1) (q k t : ℝ)
    (hi : Integrable (graphRow q k F t) (both ν)) :
    Integrable (graphRow q k F (-t)) (both ν) ∧
    (∫ z, graphRow q k F (-t) z ∂both ν) =
      (d:ℂ) * ∫ z, graphRow q k F t z ∂both ν := by
  have hd' : (d:ℂ)^2 = 1 := by
    have hs : d^2 = 1 := by rw [← sq_abs,hd,one_pow]
    exact_mod_cast hs
  have hr : ∀ᵐ z ∂both ν, F (-z) = -(d:ℂ) * F z := by
    refine ae_add_measure_iff.mpr ⟨he.mono fun z hz => by rw [hz.1,hz.2],
      (MeasurableEquiv.neg ℝ).measurableEmbedding.ae_map_iff.mpr ?_⟩
    filter_upwards [he] with z hz
    change F (- -z) = -(d:ℂ) * F (-z)
    rw [neg_neg,hz.1,hz.2,← mul_assoc,neg_mul_neg,← sq,hd',one_mul]
  have hr' : graphRow q k F (-t) ∘ MeasurableEquiv.neg ℝ =ᵐ[both ν]
      fun z => (d:ℂ) * graphRow q k F t z := by
    refine hr.mono fun z hz => ?_
    change graphRow q k F (-t) (-z) = (d:ℂ) * graphRow q k F t z
    simp only [graphRow,hz,show -t - -z = -(t-z) by ring,abs_neg,Real.sign_neg]
    push_cast
    ring
  constructor
  · rw [← both_reflect ν,integrable_map_equiv]
    exact (hi.const_mul (d:ℂ)).congr hr'.symm
  rw [← both_reflect ν,integral_map_equiv,both_reflect ν,← integral_const_mul]
  exact integral_congr_ae hr'

end GsqgSingular.Band
