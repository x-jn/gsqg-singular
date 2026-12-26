module

public import GsqgSingular.HyperplaneChoice
public import GsqgSingular.BandRows
public import GsqgSingular.HyperplaneResolventBasic
public import GsqgSingular.MonotoneBandOrder

@[expose] public section

/-!
# Identifying the Hamiltonian evolution with the graph equation

A pair (x,y) represents the function sign(z) x(|z|) + i y(|z|).
The two strips contribute equally to its squared norm. The action
identity holds for every pair in the energy space and includes the
a.e. absolute integrability of the singular row.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open MeasureTheory Set Filter
open scoped ComplexConjugate RealInnerProductSpace
open Band (Scales Profile both parity graphRow graphAction formOp)

variable {ν : Measure ℝ}
variable {q R ε : ℝ}

theorem graph_action [IsProbabilityMeasure ν] (s : Scales q R ε) (p : Profile ε ν) (k B : ℝ) (X : Graph ν) :
    ∀ᵐ t ∂both ν, Integrable (graphRow q k (parity X.fst X.snd) t) (both ν) ∧
      graphAction ν q k B (parity X.fst X.snd) t =
      parity (atFrequency s p k B X).fst (atFrequency s p k B X).snd t := by
  let Y := atFrequency s p k B X
  have hp : ∀ᵐ t ∂ν, Integrable (graphRow q k (parity X.fst X.snd) t) (both ν) ∧
      graphAction ν q k B (parity X.fst X.snd) t = parity Y.fst Y.snd t := by
    filter_upwards [p.strip,Band.action_split s p (Lp.memLp X.fst) k B 2,
      Band.action_split s p (Lp.memLp X.snd) k B 0,Band.formOp_ae s p k B 2 X.fst,
      Band.formOp_ae s p k B 0 X.snd,Lp.coeFn_smul k (formOp s p k B 0 X.snd),
      Lp.coeFn_smul k (-formOp s p k B 2 X.fst),Lp.coeFn_neg (formOp s p k B 2 X.fst)]
      with t ht hx hy hD hK h₁ h₂ h₃
    obtain ⟨hi,he⟩ := Band.graphRow_integral s p ht hx.1 hy.1
    have ht' : 0 < t := by linarith [(s.point ht).1]
    refine ⟨hi,?_⟩
    change _ = parity (k • formOp s p k B 0 X.snd) (k • (-formOp s p k B 2 X.fst)) t
    rw [graphAction,he,Band.parity_pos X.fst X.snd ht',Band.parity_pos _ _ ht',
      h₁,h₂,Pi.smul_apply,Pi.smul_apply,h₃,Pi.neg_apply,hD,hK,hx.2,hy.2]
    apply Complex.ext <;> simp
    ring
  refine ae_add_measure_iff.mpr ⟨hp,(MeasurableEquiv.neg ℝ).measurableEmbedding.ae_map_iff.mpr ?_⟩
  filter_upwards [hp] with t ht
  obtain ⟨hi,he⟩ := Band.graph_reflect q k B X.fst X.snd t ht.1
  refine ⟨hi,he.trans ?_⟩
  rw [ht.2]
  exact (Band.parity_neg _ _ _).symm

/-- Any a.e. assertion on the positive strip can be tested at the
absolute value of the coordinate on the full graph. -/
theorem both_abs (s : Scales q R ε) (p : Profile ε ν) {P : ℝ → Prop}
    (h : ∀ᵐ z ∂ν, P z) : ∀ᵐ z ∂both ν, P |z| := by
  have hp : ∀ᵐ z ∂ν, P |z| := by
    filter_upwards [p.strip,h] with z hz he
    rwa [abs_of_pos (by linarith [(s.point hz).1] : 0 < z)]
  refine ae_add_measure_iff.mpr ⟨hp,(MeasurableEquiv.neg ℝ).measurableEmbedding.ae_map_iff.mpr ?_⟩
  filter_upwards [hp] with z hz
  change P |-z|
  rwa [abs_neg]

def graphLinear (s : Scales q R ε) (p : Profile ε ν) : Graph ν →ₗ[ℝ] FullGraph ν where
  toFun X := (Band.parity_memLp s p X.fst X.snd).toLp _
  map_add' X Y := by
    apply Lp.ext
    filter_upwards [(Band.parity_memLp s p (X+Y).fst (X+Y).snd).coeFn_toLp,
      (Band.parity_memLp s p X.fst X.snd).coeFn_toLp,
      (Band.parity_memLp s p Y.fst Y.snd).coeFn_toLp,
      Lp.coeFn_add ((Band.parity_memLp s p X.fst X.snd).toLp _)
        ((Band.parity_memLp s p Y.fst Y.snd).toLp _),
      both_abs s p (Lp.coeFn_add X.fst Y.fst),both_abs s p (Lp.coeFn_add X.snd Y.snd)]
      with z h hX hY he hx hy
    rw [h,he,Pi.add_apply,hX,hY]
    simp only [parity,WithLp.add_fst,WithLp.add_snd,hx,hy,Pi.add_apply,Complex.ofReal_add]
    ring
  map_smul' c X := by
    apply Lp.ext
    filter_upwards [(Band.parity_memLp s p (c • X).fst (c • X).snd).coeFn_toLp,
      (Band.parity_memLp s p X.fst X.snd).coeFn_toLp,
      Lp.coeFn_smul c ((Band.parity_memLp s p X.fst X.snd).toLp _),
      both_abs s p (Lp.coeFn_smul c X.fst),both_abs s p (Lp.coeFn_smul c X.snd)]
      with z h hX he hx hy
    rw [h,RingHom.id_apply,he,Pi.smul_apply,hX]
    simp only [parity,WithLp.smul_fst,WithLp.smul_snd,hx,hy,Pi.smul_apply,smul_eq_mul,
      Complex.real_smul,Complex.ofReal_mul]
    ring

theorem graphLinear_norm_sq (s : Scales q R ε) (p : Profile ε ν) (X : Graph ν) :
    ‖graphLinear s p X‖ ^ 2 = 2 * ‖X‖ ^ 2 := by
  have hi := Band.parity_memLp s p X.fst X.snd
  have h := (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi
  obtain ⟨hp,hn⟩ := integrable_add_measure.mp h
  have he : (∫ z, ‖parity X.fst X.snd z‖ ^ 2 ∂ν) = ‖X‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2,← Band.mass_space,← Band.mass_space,Band.mass,Band.mass,
      ← integral_add (Lp.memLp X.fst).integrable_sq (Lp.memLp X.snd).integrable_sq]
    refine integral_congr_ae ?_
    filter_upwards [p.strip] with z hz
    rw [Band.parity_pos _ _ (by linarith [(s.point hz).1]),Complex.sq_norm,Complex.normSq_apply]
    simp [sq]
  have hneg : (∫ z, ‖parity X.fst X.snd z‖ ^ 2 ∂ν.map (MeasurableEquiv.neg ℝ)) = ‖X‖ ^ 2 := by
    rw [integral_map_equiv,← he]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      change ‖parity X.fst X.snd (-z)‖ ^ 2 = _
      rw [Band.parity_neg,norm_neg,Complex.norm_conj]
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]
  calc
    _ = ∫ z, ‖parity X.fst X.snd z‖ ^ 2 ∂both ν :=
      integral_congr_ae (hi.coeFn_toLp.mono fun _ hz => congrArg (fun w : ℂ => ‖w‖ ^ 2) hz)
    _ = _ := by rw [both,integral_add_measure hp hn,he,hneg,two_mul]

theorem graphLinear_norm (s : Scales q R ε) (p : Profile ε ν) (X : Graph ν) :
    ‖graphLinear s p X‖ = Real.sqrt 2 * ‖X‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [graphLinear_norm_sq,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

def graphMap (s : Scales q R ε) (p : Profile ε ν) : Graph ν →L[ℝ] FullGraph ν :=
  (graphLinear s p).mkContinuous (Real.sqrt 2) (fun X => (graphLinear_norm s p X).le)

theorem graphMap_ae (s : Scales q R ε) (p : Profile ε ν) (X : Graph ν) :
    (graphMap s p X : ℝ → ℂ) =ᵐ[both ν] parity X.fst X.snd :=
  (Band.parity_memLp s p X.fst X.snd).coeFn_toLp

theorem graphMap_norm (s : Scales q R ε) (p : Profile ε ν) (X : Graph ν) :
    ‖graphMap s p X‖ = Real.sqrt 2 * ‖X‖ := graphLinear_norm s p X

theorem graphMap_injective (s : Scales q R ε) (p : Profile ε ν) :
    Function.Injective (graphMap s p) := by
  intro x y h
  have hc : ‖graphMap s p (x-y)‖ = 0 := by rw [map_sub,h,sub_self,norm_zero]
  rw [graphMap_norm,mul_eq_zero,or_iff_right (by positivity : Real.sqrt 2 ≠ 0),
    norm_eq_zero,sub_eq_zero] at hc
  exact hc

end GsqgSingular.Hyperplane
