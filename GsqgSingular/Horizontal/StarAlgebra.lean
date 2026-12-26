/- Adapted from Jianuo Xu, https://github.com/x-jn/gsqg-blowup, Gsqg/StarAlgebra.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0.
   https://creativecommons.org/licenses/by/4.0/
   Imports and namespace changed for the present strip construction. -/
module

public import GsqgSingular.Horizontal.ComplexStar
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

@[expose] public section

/-!
# The complex horizontal Wiener algebra (§3.1)

The synthesis map is injective on L¹(𝔪). Its connection with complex
convolution lets us transport the pointwise algebra laws. The norm estimate
uses the measurable tests of the mixed convolution identity.
-/

open MeasureTheory Filter Set
open scoped ENNReal ComplexConjugate
noncomputable section
namespace GsqgSingular.Horizontal.StarAlgebra
open Mixed ComplexStar

variable {f g : ℝ → ℂ}

theorem phase_integrable (hf : Integrable f mixed) (x : ℝ) :
    Integrable (fun k => Complex.exp (↑(k*x) * Complex.I) * f k) mixed :=
  hf.bdd_mul (by fun_prop) (ae_of_all _ fun k => (Complex.norm_exp_ofReal_mul_I (k*x)).le)

theorem inverse_congr (h : f =ᵐ[mixed] g) : inverse f = inverse g := by
  ext x
  apply integral_congr_ae
  filter_upwards [h] with k hk
  rw [hk]

theorem inverse_add (hf : Integrable f mixed) (hg : Integrable g mixed) :
    inverse (f + g) = inverse f + inverse g := by
  funext x
  simp only [inverse, Pi.add_apply, mul_add]
  exact integral_add (phase_integrable hf x) (phase_integrable hg x)

theorem inverse_smul (c : ℂ) (f : ℝ → ℂ) :
    inverse (c • f) = c • inverse f := by
  funext x
  simp only [inverse, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
  exact integral_const_mul _ _

theorem inverse_conj (f : ℝ → ℂ) (x : ℝ) :
    inverse (fun k => conj (f k)) x = conj (inverse f (-x)) := by
  rw [inverse, inverse, ← integral_conj]
  simp only [mul_neg, Complex.ofReal_neg, neg_mul, map_mul, ← Complex.exp_conj,
    map_neg, Complex.conj_ofReal, Complex.conj_I, neg_neg]

/-- In the nonnegative real case the inverse transform is the
characteristic function of a finite measure. -/
theorem charFun_density {a : ℝ → ℝ} (ha : Integrable a mixed) (hp : ∀ k, 0 ≤ a k) :
    charFun (mixed.withDensity (fun k => ENNReal.ofReal (a k))) =
      inverse (fun k => ↑(a k)) := by
  funext x
  rw [charFun_apply_real, integral_withDensity_eq_integral_toReal_smul₀
    ha.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), inverse]
  apply integral_congr_ae
  refine ae_of_all _ fun k => ?_
  simp only [ENNReal.toReal_ofReal (hp k), Complex.real_smul, Complex.ofReal_mul]
  rw [mul_comm (x : ℂ), mul_comm]

/-- Uniqueness for real coefficients via the two nonnegative integrable
functions a + |a| and |a|. -/
theorem inverse_real_eq_zero {a : ℝ → ℝ} (ha : Integrable a mixed)
    (h : inverse (fun k => ↑(a k)) = 0) : a =ᵐ[mixed] 0 := by
  let b := fun k => ‖a k‖
  have hb : Integrable b mixed := ha.norm
  have hp : ∀ k, 0 ≤ (a + b) k := fun k => by
    simpa only [Pi.add_apply, b, Real.norm_eq_abs] using neg_le_iff_add_nonneg'.mp
      (neg_le_abs (a k))
  have := isFiniteMeasure_withDensity_ofReal (ha.add hb).2
  have := isFiniteMeasure_withDensity_ofReal hb.2
  have he : mixed.withDensity (fun k => ENNReal.ofReal ((a+b) k)) =
      mixed.withDensity (fun k => ENNReal.ofReal (b k)) := by
    apply Measure.ext_of_charFun
    rw [charFun_density (ha.add hb) hp, charFun_density hb (fun k => norm_nonneg (a k))]
    have ht : (fun k => (((a+b) k : ℝ) : ℂ)) =
        (fun k => (a k : ℂ)) + (fun k => (b k : ℂ)) := by
      funext k
      simp only [Pi.add_apply, Complex.ofReal_add]
    rw [ht, inverse_add (f := fun k => (a k : ℂ)) (g := fun k => (b k : ℂ))
      ha.ofReal hb.ofReal, h, zero_add]
  have he' := (withDensity_eq_iff_of_sigmaFinite (ha.add hb).aemeasurable.ennreal_ofReal
    hb.aemeasurable.ennreal_ofReal).mp he
  filter_upwards [he'] with k hk
  exact add_eq_right.mp ((ENNReal.ofReal_eq_ofReal_iff (hp k) (norm_nonneg (a k))).mp hk)

/-- The real part is recovered by adding the conjugate transform at
the reflected spatial point. -/
theorem inverse_re_eq_zero (hf : Integrable f mixed) (h : inverse f = 0) :
    (fun k => (f k).re) =ᵐ[mixed] 0 := by
  refine inverse_real_eq_zero hf.re ?_
  have hc : Integrable (fun k => conj (f k)) mixed :=
    hf.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hf.1)
      (ae_of_all _ fun k => by simp)
  have he : f + (fun k => conj (f k)) = (2 : ℂ) • (fun k => ((f k).re : ℂ)) := by
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.add_conj,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hsum := inverse_add hf hc
  rw [he, inverse_smul, h, zero_add] at hsum
  funext x
  have hx := congrFun hsum x
  simp only [Pi.smul_apply, smul_eq_mul, inverse_conj, h, Pi.zero_apply, map_zero] at hx
  exact (mul_eq_zero.mp hx).resolve_left (by norm_num)

theorem inverse_eq_zero (hf : Integrable f mixed) (h : inverse f = 0) :
    f =ᵐ[mixed] 0 := by
  have hi : inverse (Complex.I • f) = 0 := by rw [inverse_smul, h, smul_zero]
  filter_upwards [inverse_re_eq_zero hf h, inverse_re_eq_zero (hf.smul Complex.I) hi]
    with k hk hi'
  exact Complex.ext hk (by simpa [Complex.I_mul_re] using hi')

/-- Uniqueness for complex L¹(𝔪), including the discrete coefficients. -/
theorem inverse_injective_ae (hf : Integrable f mixed) (hg : Integrable g mixed)
    (h : inverse f = inverse g) : f =ᵐ[mixed] g := by
  have he : inverse (f - g) = 0 := by
    funext x
    simp only [inverse, Pi.sub_apply, mul_sub, Pi.zero_apply]
    rw [integral_sub (phase_integrable hf x) (phase_integrable hg x)]
    exact sub_eq_zero.mpr (congrFun h x)
  filter_upwards [inverse_eq_zero (hf.sub hg) he] with k hk
  exact sub_eq_zero.mp hk


/-- A measurable unit-ball multiplier realizing the L¹ norm, even
for a representative which is only a.e. strongly measurable. -/
theorem phase_test (hf : Integrable f mixed) :
    ∃ φ : ℝ → ℂ, Measurable φ ∧ (∀ k, ‖φ k‖ ≤ 1) ∧
      ‖∫ k, φ k * f k ∂mixed‖ = ∫ k, ‖f k‖ ∂mixed := by
  let u := hf.aestronglyMeasurable.mk f
  have hu : Measurable u := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let φ := fun k => (‖u k‖ : ℂ) / u k
  refine ⟨φ, by unfold φ; fun_prop, ?_, ?_⟩
  · intro k
    simp only [φ, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact div_self_le_one _
  · have he : (fun k => φ k * f k) =ᵐ[mixed] (fun k => (‖f k‖ : ℂ)) := by
      filter_upwards [show f =ᵐ[mixed] u from hf.aestronglyMeasurable.ae_eq_mk] with k hk
      rw [hk]
      by_cases h : u k = 0
      · simp [h]
      exact div_mul_cancel₀ _ h
    rw [integral_congr_ae he, integral_complex_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]

/-- Submultiplicativity for arbitrary complex coefficients. -/
theorem norm_complexStar_le (hf : Integrable f mixed) (hg : Integrable g mixed) :
    (∫ k, ‖complexStar f g k‖ ∂mixed) ≤
      (∫ k, ‖f k‖ ∂mixed) * ∫ k, ‖g k‖ ∂mixed := by
  obtain ⟨φ, hφ, hb, he⟩ := phase_test (integrable_complexStar hf hg)
  rw [← he, complexStar_test hf hg hφ hb, ← integral_prod_mul]
  apply norm_integral_le_of_norm_le (hf.norm.mul_prod hg.norm)
  refine ae_of_all _ fun z => ?_
  simp only [norm_mul]
  exact mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hb _)

/-- The inverse integral defines a continuous function on all of ℝ. -/
theorem continuous_inverse (hf : Integrable f mixed) : Continuous (inverse f) := by
  refine continuous_of_dominated (F := fun x k => Complex.exp (↑(k*x) * Complex.I) * f k)
    (fun x => (phase_integrable hf x).1) ?_ hf.norm (ae_of_all _ fun k => by fun_prop)
  intro x
  refine ae_of_all _ fun k => ?_
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, le_refl]

/-- The horizontal L∞ estimate with constant one. -/
theorem norm_inverse_le (f : ℝ → ℂ) (x : ℝ) :
    ‖inverse f x‖ ≤ ∫ k, ‖f k‖ ∂mixed := by
  unfold inverse
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The type synonym gives L¹(𝔪) the convolution product while
retaining the original L¹ metric and complex vector space. -/
def Coefficients : Type := ℝ →₁[mixed] ℂ

namespace Coefficients

instance : NormedAddCommGroup Coefficients := inferInstanceAs (NormedAddCommGroup (ℝ →₁[mixed] ℂ))
instance : NormedSpace ℂ Coefficients := inferInstanceAs (NormedSpace ℂ (ℝ →₁[mixed] ℂ))
instance : CompleteSpace Coefficients := inferInstanceAs (CompleteSpace (ℝ →₁[mixed] ℂ))

/-- The original L¹ element. -/
def toL1 (a : Coefficients) : ℝ →₁[mixed] ℂ := a

/-- Horizontal synthesis. -/
def synth (a : Coefficients) := inverse a.toL1

theorem synth_injective : Function.Injective synth := by
  intro a b h
  exact Lp.ext (inverse_injective_ae (L1.integrable_coeFn a.toL1) (L1.integrable_coeFn b.toL1) h)

@[simp] theorem synth_add (a b : Coefficients) :
    synth (a+b) = synth a + synth b :=
  (inverse_congr (Lp.coeFn_add a.toL1 b.toL1)).trans
    (inverse_add (L1.integrable_coeFn _) (L1.integrable_coeFn _))

@[simp] theorem synth_smul (c : ℂ) (a : Coefficients) :
    synth (c • a) = c • synth a :=
  (inverse_congr (Lp.coeFn_smul c a.toL1)).trans (inverse_smul c _)

@[simp] theorem synth_zero : synth 0 = 0 := by
  simpa using synth_smul (0 : ℂ) (0 : Coefficients)

instance : One Coefficients :=
  ⟨(integrable_spike mixed_zero (1 : ℂ)).toL1 _⟩

instance : Mul Coefficients :=
  ⟨fun a b => (integrable_complexStar (L1.integrable_coeFn a.toL1)
    (L1.integrable_coeFn b.toL1)).toL1 _⟩

theorem one_spec : (1 : Coefficients).toL1 =ᵐ[mixed] spike (1 : ℂ) :=
  (integrable_spike mixed_zero (1 : ℂ)).coeFn_toL1

theorem mul_spec (a b : Coefficients) :
    (a*b).toL1 =ᵐ[mixed] complexStar a.toL1 b.toL1 :=
  (integrable_complexStar (L1.integrable_coeFn a.toL1) (L1.integrable_coeFn b.toL1)).coeFn_toL1

@[simp] theorem synth_one : synth 1 = 1 := by
  rw [synth, inverse_congr one_spec]
  funext x
  refine Eq.trans ?_ (integral_spike mixed_zero (1 : ℂ))
  apply integral_congr_ae
  refine ae_of_all _ fun k => ?_
  by_cases hk : k = 0
  · simp [hk]
  simp [spike_ne _ hk]

@[simp] theorem synth_mul (a b : Coefficients) :
    synth (a*b) = synth a * synth b := by
  rw [synth, inverse_congr (mul_spec a b)]
  exact funext (inverse_complexStar (L1.integrable_coeFn a.toL1) (L1.integrable_coeFn b.toL1))

theorem norm_mul_bound (a b : Coefficients) : ‖a*b‖ ≤ ‖a‖ * ‖b‖ := by
  change ‖(a*b).toL1‖ ≤ ‖a.toL1‖ * ‖b.toL1‖
  have he : (fun k => ‖(a*b).toL1 k‖) =ᵐ[mixed]
      (fun k => ‖complexStar a.toL1 b.toL1 k‖) := by
    filter_upwards [mul_spec a b] with k hk
    rw [hk]
  simp only [L1.norm_eq_integral_norm, integral_congr_ae he]
  exact norm_complexStar_le (L1.integrable_coeFn _) (L1.integrable_coeFn _)

/-- The convolution unit is exactly the atom at zero and has norm one. -/
instance : NormOneClass Coefficients where
  norm_one := by
    change ‖(1 : Coefficients).toL1‖ = 1
    rw [L1.norm_eq_integral_norm]
    refine Eq.trans ?_ (integral_spike mixed_zero (1 : ℝ))
    apply integral_congr_ae
    filter_upwards [one_spec] with k hk
    rw [hk]
    by_cases h : k = 0
    · simp [h]
    simp [spike_ne _ h]

instance : NormedCommRing Coefficients where
  mul_assoc a b c := synth_injective (by simp [mul_assoc])
  mul_comm a b := synth_injective (by simp [mul_comm])
  one_mul a := synth_injective (by simp)
  mul_one a := synth_injective (by simp)
  zero_mul a := synth_injective (by simp)
  mul_zero a := synth_injective (by simp)
  left_distrib a b c := synth_injective (by simp [mul_add])
  right_distrib a b c := synth_injective (by simp [add_mul])
  dist_eq := dist_eq_norm_neg_add
  norm_mul_le := norm_mul_bound

instance : NormedAlgebra ℂ Coefficients where
  toAlgebra := Algebra.ofModule'
    (fun c a => synth_injective (by simp))
    (fun c a => synth_injective (by simp))
  norm_smul_le := norm_smul_le

/-- Horizontal synthesis as an injective algebra homomorphism. -/
def synthHom : Coefficients →ₐ[ℂ] (ℝ → ℂ) where
  toFun := synth
  map_one' := synth_one
  map_zero' := synth_zero
  map_mul' := synth_mul
  map_add' := synth_add
  commutes' c := by simp [Algebra.algebraMap_eq_smul_one]

theorem synthHom_injective : Function.Injective synthHom := synth_injective



/-- Form the coefficient class of any integrable representative. -/
def ofIntegrable (f : ℝ → ℂ) (hf : Integrable f mixed) : Coefficients := hf.toL1 f

@[simp] theorem synth_ofIntegrable (hf : Integrable f mixed) :
    synth (ofIntegrable f hf) = inverse f := inverse_congr hf.coeFn_toL1

/-- The product is independent of the choice of L¹ representatives. -/
theorem mul_ofIntegrable (hf : Integrable f mixed) (hg : Integrable g mixed) :
    ofIntegrable f hf * ofIntegrable g hg =
      ofIntegrable (complexStar f g) (integrable_complexStar hf hg) := by
  apply synth_injective
  simp only [synth_mul, synth_ofIntegrable]
  exact (funext (inverse_complexStar hf hg)).symm

theorem continuous_synth (a : Coefficients) : Continuous (synth a) :=
  continuous_inverse (L1.integrable_coeFn a.toL1)

theorem norm_synth_le (a : Coefficients) (x : ℝ) : ‖synth a x‖ ≤ ‖a‖ :=
  (norm_inverse_le a.toL1 x).trans_eq (L1.norm_eq_integral_norm _).symm

/-- Evaluation in physical space is uniformly Lipschitz, so convergence
in the coefficient norm implies uniform convergence on the whole line. -/
theorem dist_synth_le (a b : Coefficients) (x : ℝ) :
    dist (synth a x) (synth b x) ≤ dist a b := by
  have h : synth (a-b) = synth a - synth b := map_sub synthHom a b
  simpa only [dist_eq_norm, h, Pi.sub_apply] using norm_synth_le (a-b) x

end Coefficients
end GsqgSingular.Horizontal.StarAlgebra
