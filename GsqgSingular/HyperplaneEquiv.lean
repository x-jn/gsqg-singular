module

public import GsqgSingular.HyperplaneGraph
public import GsqgSingular.HyperplaneComplex

@[expose] public section

/-!
# Odd and even coordinates of an arbitrary complex graph

There is no reflection hypothesis on the input graph. Splitting the
odd and even parts into their real and imaginary components gives the
two independent real Hamiltonian systems. The reconstruction map is a
linear equivalence over the reals with exact norm factor √2.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open MeasureTheory Set Filter
open scoped ComplexConjugate
open Band (Scales Profile Space both parity)

variable {ν : Measure ℝ} {q R ε : ℝ}

theorem both_pair {P : ℝ → Prop} :
    (∀ᵐ z ∂both ν, P z) ↔ (∀ᵐ z ∂ν, P z ∧ P (-z)) := by
  rw [both,ae_add_measure_iff,(MeasurableEquiv.neg ℝ).measurableEmbedding.ae_map_iff,
    eventually_and]
  rfl

def squarePair (f : FullGraph ν) (z : ℝ) := ‖f z‖ ^ 2 + ‖f (-z)‖ ^ 2

theorem squarePair_integral (f : FullGraph ν) :
    Integrable (squarePair f) ν ∧ (∫ z, squarePair f z ∂ν) = ‖f‖ ^ 2 := by
  have h := (memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).mp (Lp.memLp f)
  obtain ⟨hp,hn⟩ := integrable_add_measure.mp h
  have hn' : Integrable (fun z => ‖f (-z)‖ ^ 2) ν := (integrable_map_equiv _ _).mp hn
  refine ⟨hp.add hn',?_⟩
  have he : ‖f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂both ν := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  rw [he]
  change (∫ z, ‖f z‖ ^ 2 + ‖f (-z)‖ ^ 2 ∂ν) =
    ∫ z, ‖f z‖ ^ 2 ∂(ν + ν.map (MeasurableEquiv.neg ℝ))
  rw [integral_add hp hn',integral_add_measure hp hn,integral_map_equiv]
  rfl

def pairGraph (s : Scales q R ε) (p : Profile ε ν) : Pair (Graph ν) →L[ℝ] FullGraph ν :=
  (graphMap s p).comp copy₁ + Complex.I • (graphMap s p).comp copy₂

theorem pairGraph_ae (s : Scales q R ε) (p : Profile ε ν) (X : Pair (Graph ν)) :
    ∀ᵐ z ∂both ν, pairGraph s p X z =
      parity X.fst.fst X.fst.snd z + Complex.I * parity X.snd.fst X.snd.snd z := by
  filter_upwards [Lp.coeFn_add (graphMap s p X.fst) (Complex.I • graphMap s p X.snd),
    Lp.coeFn_smul Complex.I (graphMap s p X.snd),
    graphMap_ae s p X.fst,graphMap_ae s p X.snd] with z ha hs hx hy
  change (graphMap s p X.fst + Complex.I • graphMap s p X.snd) z = _
  rw [ha,Pi.add_apply,hs,Pi.smul_apply,smul_eq_mul,hx,hy]

private theorem norm_pair_algebra (z w : ℂ) :
    ‖z + Complex.I * w‖ ^ 2 + ‖-conj z + Complex.I * (-conj w)‖ ^ 2 =
      (‖z‖ ^ 2 + ‖-conj z‖ ^ 2) + (‖w‖ ^ 2 + ‖-conj w‖ ^ 2) := by
  simp [Complex.sq_norm,Complex.normSq_apply]
  ring

theorem pairGraph_norm_sq (s : Scales q R ε) (p : Profile ε ν) (X : Pair (Graph ν)) :
    ‖pairGraph s p X‖ ^ 2 = 2 * ‖X‖ ^ 2 := by
  have hx := squarePair_integral (graphMap s p X.fst)
  have hy := squarePair_integral (graphMap s p X.snd)
  have h : ‖pairGraph s p X‖ ^ 2 =
      ‖graphMap s p X.fst‖ ^ 2 + ‖graphMap s p X.snd‖ ^ 2 := by
    rw [← (squarePair_integral _).2,← hx.2,← hy.2,← integral_add hx.1 hy.1]
    apply integral_congr_ae
    filter_upwards [both_pair.mp (pairGraph_ae s p X),both_pair.mp (graphMap_ae s p X.fst),
      both_pair.mp (graphMap_ae s p X.snd)] with z ha h₁ h₂
    simp only [squarePair,ha.1,ha.2,h₁.1,h₁.2,h₂.1,h₂.2,Band.parity_neg]
    exact norm_pair_algebra _ _
  rw [h,graphMap_norm,graphMap_norm,mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    WithLp.prod_norm_sq_eq_of_L2 X,mul_add]

theorem pairGraph_norm (s : Scales q R ε) (p : Profile ε ν) (X : Pair (Graph ν)) :
    ‖pairGraph s p X‖ = Real.sqrt 2 * ‖X‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [pairGraph_norm_sq,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem pairGraph_injective (s : Scales q R ε) (p : Profile ε ν) :
    Function.Injective (pairGraph s p) := by
  intro X Y h
  have hc : ‖pairGraph s p (X-Y)‖ = 0 := by rw [map_sub,h,sub_self,norm_zero]
  rw [pairGraph_norm,mul_eq_zero,or_iff_right (by positivity : Real.sqrt 2 ≠ 0),
    norm_eq_zero,sub_eq_zero] at hc
  exact hc

theorem pairGraph_surjective (s : Scales q R ε) (p : Profile ε ν) :
    Function.Surjective (pairGraph s p) := by
  intro f
  obtain ⟨hp,hn⟩ := memLp_add_measure.mp (Lp.memLp f)
  have hn' : MemLp (fun z => f (-z)) 2 ν := (MeasurableEquiv.neg ℝ).memLp_map_measure_iff.mp hn
  have hx : MemLp (fun z => 2⁻¹ * ((f z).re - (f (-z)).re)) 2 ν :=
    (hp.re.sub hn'.re).const_mul _
  have hy : MemLp (fun z => 2⁻¹ * ((f z).im + (f (-z)).im)) 2 ν :=
    (hp.im.add hn'.im).const_mul _
  have hu : MemLp (fun z => 2⁻¹ * ((f z).im - (f (-z)).im)) 2 ν :=
    (hp.im.sub hn'.im).const_mul _
  have hv : MemLp (fun z => -(2⁻¹) * ((f z).re + (f (-z)).re)) 2 ν :=
    (hp.re.add hn'.re).const_mul _
  let X : Graph ν := WithLp.toLp 2 (hx.toLp _,hy.toLp _)
  let Y : Graph ν := WithLp.toLp 2 (hu.toLp _,hv.toLp _)
  let V : Pair (Graph ν) := WithLp.toLp 2 (X,Y)
  refine ⟨V,Lp.ext (both_pair.mpr ?_)⟩
  filter_upwards [p.strip,both_pair.mp (pairGraph_ae s p V),hx.coeFn_toLp,hy.coeFn_toLp,
    hu.coeFn_toLp,hv.coeFn_toLp] with z hz he hx' hy' hu' hv'
  have hz' : 0 < z := by linarith [(s.point hz).1]
  rw [he.1,he.2,Band.parity_neg,Band.parity_neg,Band.parity_pos _ _ hz',Band.parity_pos _ _ hz']
  change ((hx.toLp _ z : ℂ) + Complex.I * (hy.toLp _ z : ℂ) +
    Complex.I * ((hu.toLp _ z : ℂ) + Complex.I * (hv.toLp _ z : ℂ)) = f z) ∧
    (-conj ((hx.toLp _ z : ℂ) + Complex.I * (hy.toLp _ z : ℂ)) +
      Complex.I * (-conj ((hu.toLp _ z : ℂ) + Complex.I * (hv.toLp _ z : ℂ))) = f (-z))
  rw [hx',hy',hu',hv']
  constructor <;> apply Complex.ext <;> simp <;> ring

def graphEquiv (s : Scales q R ε) (p : Profile ε ν) : Pair (Graph ν) ≃L[ℝ] FullGraph ν :=
  ContinuousLinearEquiv.ofHomothety
    (LinearEquiv.ofBijective (pairGraph s p).toLinearMap
      ⟨pairGraph_injective s p,pairGraph_surjective s p⟩)
    (Real.sqrt 2) (by positivity) (pairGraph_norm s p)

theorem graphEquiv_apply (s : Scales q R ε) (p : Profile ε ν) (X : Pair (Graph ν)) :
    graphEquiv s p X = pairGraph s p X := rfl

theorem graphEquiv_norm (s : Scales q R ε) (p : Profile ε ν) (X : Pair (Graph ν)) :
    ‖graphEquiv s p X‖ = Real.sqrt 2 * ‖X‖ := pairGraph_norm s p X

theorem graphEquiv_symm_norm (s : Scales q R ε) (p : Profile ε ν) (f : FullGraph ν) :
    ‖(graphEquiv s p).symm f‖ = (Real.sqrt 2)⁻¹ * ‖f‖ := by
  rw [eq_inv_mul_iff_mul_eq₀ (by positivity : Real.sqrt 2 ≠ 0),← graphEquiv_norm s p,
    ContinuousLinearEquiv.apply_symm_apply]

end GsqgSingular.Hyperplane
