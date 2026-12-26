/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepEmbed
public import GsqgSingular.PropagatorLift

@[expose] public section

/-!
# Classical graph responses to continuous potentials

All times are included. At the two endpoints the differential equation
is interpreted one-sidedly. The initial point is kept separate from the
equation so that either selection of it can use the same uniqueness and
difference arguments.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set MeasureTheory Propagator Hyperplane Horizontal.VerticalJet
open Propagator.StripProfile (jetForcing)
open Band (density Scales)

abbrev Course (ε : ℝ) (M : ℕ) (a : ℝ) := C(Icc a 0,Jet (domain ε) M)

variable {ε α R a d k : ℝ} {φ : ℝ → ℝ} {M : ℕ}
    (w : StripProfile α ε φ) (S : Schedule a 0 d)

def IsResponse (k : ℝ) (N X : Course ε M a) : Prop :=
  ∀ t ∈ Icc a 0, HasDerivWithinAt (extend X)
    (w.jetField S M k t (extend X t) + jetForcing S k (extend N) t) (Icc a 0) t

theorem forcing_continuousOn (k : ℝ) (N : Course ε M a) :
    ContinuousOn (jetForcing S k (extend N)) (Icc a 0) :=
  (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
    (S.cont_lam.mul continuousOn_const))).smul (extend_continuousOn N)

theorem response_curve {X : ℝ → Jet (domain ε) M} {N : Course ε M a} (ha : a ≤ 0)
    {x : Jet (domain ε) M}
    (hX : Propagator.Solves (w.jetField S M k) (jetForcing S k (extend N)) a 0 a x X) :
    IsResponse w S k N (curve hX.continuousOn) ∧
    extend (curve hX.continuousOn) a = x := by
  have hA := w.jetField_continuousOn S M k
  have hF := forcing_continuousOn S k N
  have hs := left_mem_Icc.mpr ha
  have eq := solves_unique hA (hF.intervalIntegrable_of_Icc ha) hs hX (solve_solves hA hF hs x)
  have hc : EqOn (extend (curve hX.continuousOn)) X (Icc a 0) := fun _ ht => extend_on _ ht
  refine ⟨?_,(hc hs).trans hX.2.1⟩
  intro t ht
  have hd := solve_deriv hA hF hs x t ht
  rw [(hc.trans eq) ht]
  exact hd.congr_of_mem (hc.trans eq) ht

theorem response_exists (ha : a ≤ 0) (k : ℝ) (N : Course ε M a) (x : Jet (domain ε) M) :
    ∃ X, IsResponse w S k N X ∧ extend X a = x := by
  have hX := solve_solves (w.jetField_continuousOn S M k) (forcing_continuousOn S k N)
    (left_mem_Icc.mpr ha) x
  exact ⟨_,response_curve w S ha hX⟩

variable {w S} {N N' X X' : Course ε M a}

theorem IsResponse.unique (ha : a ≤ 0) (h : IsResponse w S k N X)
    (h' : IsResponse w S k N X') (he : extend X a = extend X' a) : X = X' := by
  have hA := w.jetField_continuousOn S M k
  have hF := forcing_continuousOn S k N
  have hs := left_mem_Icc.mpr ha
  have eq := (solve_unique hA hF hs h he).trans (solve_unique hA hF hs h' rfl).symm
  exact ContinuousMap.ext fun t =>
    (extend_on X t.property).symm.trans ((eq t.property).trans (extend_on X' t.property))

theorem IsResponse.sub (h : IsResponse w S k N X) (h' : IsResponse w S k N' X') :
    IsResponse w S k (N-N') (X-X') := by
  intro t ht
  rw [extend_sub,extend_sub,Pi.sub_apply,map_sub,jetForcing,Pi.sub_apply,smul_sub,sub_add_sub_comm]
  exact (h t ht).sub (h' t ht)

theorem zero_response (w : StripProfile α ε φ) (S : Schedule a 0 d)
    (N : Course ε M a) : IsResponse w S 0 N 0 := by
  intro t ht
  have he : extend (0 : Course ε M a) = 0 := by
    funext r
    by_cases hr : r ∈ Icc a 0
    · rw [extend_on _ hr]; rfl
    · simp [extend,hr]
  rw [he,Pi.zero_apply,map_zero,jetForcing,mul_zero,Complex.ofReal_zero,mul_zero,zero_smul,
    add_zero]
  exact (hasDerivWithinAt_const _ _ _)

open scoped ComplexConjugate

theorem extend_bar (N : Course ε M a) :
    extend (barPath N) = barMap (domain ε) M ∘ extend N := by
  funext t
  by_cases ht : t ∈ Icc a 0
  · rw [extend_on _ ht,Function.comp_apply,extend_on _ ht]; rfl
  · simp only [extend,dite_eq_right ht,Function.comp_apply,map_zero]

theorem generator_bar (w : StripProfile α ε φ) (k B : ℝ) (z : Jet (domain ε) M) :
    w.generatorCLM M (-k) B (barJet z) = barJet (w.generatorCLM M k B z) := by
  obtain ⟨hl,hd⟩ := domain_geometry w.width w.thin
  apply coord_zero_injective _ _ hl hd
  refine ContinuousMap.ext fun y => ?_
  rw [coord_barJet,w.generatorCLM_apply,w.generatorCLM_apply]
  simp only [GraphKernel.generator,GraphKernel.frozen,GraphKernel.blockIntegral,← integral_conj,
    GraphKernel.blockDensity,abs_neg,value_bar,map_mul,map_sub,map_add,map_neg,
    Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg,mul_neg,neg_mul]

theorem IsResponse.neg (h : IsResponse w S k N X) :
    IsResponse w S (-k) (barPath N) (barPath X) := by
  intro t ht
  have hd := (barMap (domain ε) M).hasFDerivAt.comp_hasDerivWithinAt t (h t ht)
  rw [extend_bar,extend_bar,Function.comp_apply,jetForcing,Function.comp_apply]
  rw [map_add] at hd
  change HasDerivWithinAt _
    (w.generatorCLM M (S.lam t * (-k)) (S.shear t) (barJet (extend X t)) +
      (Complex.I * ((S.lam t * (-k):ℝ):ℂ)) • barJet (extend N t)) _ _
  rw [mul_neg,generator_bar]
  simp only [barMap_apply,jetForcing,barJet_smul,map_mul,Complex.conj_I,
    Complex.conj_ofReal,Complex.ofReal_neg,neg_mul,mul_neg] at hd ⊢
  exact hd

end GsqgSingular.WeightedStep
