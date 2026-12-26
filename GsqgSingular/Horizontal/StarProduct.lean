/- Adapted from Jianuo Xu, https://github.com/x-jn/gsqg-blowup, Gsqg/StarProduct.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0.
   https://creativecommons.org/licenses/by/4.0/
   Imports and namespace changed for the present strip construction. -/
module

public import GsqgSingular.Horizontal.Push
public import GsqgSingular.Horizontal.StarAlgebra
public import Mathlib.Analysis.Normed.Module.HahnBanach

@[expose] public section

/-!
# Banach-valued horizontal products (§3.1, nl:star)

The target of a continuous bilinear map need not be one of its inputs.
In particular this applies to products of vertical profiles and to scalar
evaluation. The same output represents all spatial points and all
continuous seminorms, for either of the two frequency measures.
-/

open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace GsqgSingular.Horizontal.StarProduct
open Mixed

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
  {m : Measure ℝ} {f : ℝ → E} {g : ℝ → F} {h : ℝ → G}

/-- Fourier synthesis of a profile-valued coefficient. -/
def synth (m : Measure ℝ) (f : ℝ → E) (x : ℝ) : E :=
  ∫ k, Complex.exp (↑(k*x) * Complex.I) • f k ∂m

theorem synth_map (T : E →L[ℂ] F) (hf : Integrable f m) (x : ℝ) :
    synth m (fun k => T (f k)) x = T (synth m f x) := by
  unfold synth
  rw [← T.integral_comp_comm (Push.integrable_phase (S := fun k => k) hf measurable_id x)]
  simp only [map_smul]

/-- Scalar synthesis is the inverse transform of the complex algebra. -/
theorem synth_scalar (a : ℝ → ℂ) : synth mixed a = ComplexStar.inverse a := rfl

/-- Uniqueness for Banach-valued coefficients. We separate *integrals*
over measurable subsets by the dual, so this proof does not take an
uncountable intersection of full-measure sets. -/
theorem synth_injective_ae {u : ℝ → E} (hf : Integrable f mixed)
    (hu : Integrable u mixed) (he : synth mixed f = synth mixed u) :
    f =ᵐ[mixed] u := by
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hf hu ?_
  intro s hs _
  have hall : ∀ T : E →L[ℂ] ℂ, T (∫ k in s, f k ∂mixed) = T (∫ k in s, u k ∂mixed) := by
    intro T
    rw [← T.integral_comp_comm hf.integrableOn, ← T.integral_comp_comm hu.integrableOn]
    apply integral_congr_ae
    apply ae_restrict_of_ae
    refine StarAlgebra.inverse_injective_ae (T.integrable_comp hf) (T.integrable_comp hu) ?_
    rw [← synth_scalar, ← synth_scalar]
    funext x
    rw [synth_map T hf, synth_map T hu, he]
  obtain ⟨T, _, hT⟩ := exists_dual_vector'' ℂ
    ((∫ k in s, f k ∂mixed) - ∫ k in s, u k ∂mixed)
  rw [map_sub, hall T, sub_self] at hT
  exact sub_eq_zero.mp (norm_eq_zero.mp (Complex.ofReal_eq_zero.mp hT.symm))

variable [SigmaFinite m]

/-- Push one bilinear product through addition of frequencies. Integrability
is required only of the two input coefficients. The output estimates allow
unbounded, nonintegrable majorants. -/
theorem product (hm : (m ∗ m) ≪ m) (B : E →L[ℂ] F →L[ℂ] G)
    (hf : Integrable f m) (hg : Integrable g m) :
    ∃ H : ℝ → G, Integrable H m ∧
      (∀ x, synth m H x = B (synth m f x) (synth m g x)) ∧
      (∀ p : Seminorm ℝ G, Continuous p → ∀ a b : ℝ → ℝ≥0∞,
        AEMeasurable a m → AEMeasurable b m →
        (∀ᵐ z ∂m.prod m, ENNReal.ofReal (p (B (f z.1) (g z.2))) ≤ a z.1 * b z.2) →
        (fun k => ENNReal.ofReal (p (H k))) ≤ᵐ[m] Wiener.star m a b) := by
  let M := fun z : ℝ × ℝ => B (f z.1) (g z.2)
  have hi : Integrable M (m.prod m) :=
    hf.op_fst_snd (by fun_prop) ⟨‖B‖, B.le_opNorm₂⟩ hg
  obtain ⟨H, hH, ht, hp⟩ := Push.push (μ := m.prod m) (ν := m)
    (S := fun z : ℝ × ℝ => z.1+z.2) measurable_add hm hi
  refine ⟨H, hH, ?_, ?_⟩
  · intro x
    have he := ht (fun k => Complex.exp (↑(k*x) * Complex.I)) (by fun_prop)
      (fun k => (Complex.norm_exp_ofReal_mul_I (k*x)).le)
    refine he.symm.trans ?_
    refine Eq.trans ?_ (integral_prod_bilin B (Push.integrable_phase (S := fun k => k) hf measurable_id x)
      (Push.integrable_phase (S := fun k => k) hg measurable_id x))
    apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    simp only [M, add_mul, Complex.ofReal_add, Complex.exp_add, map_smul,
      mul_smul]
    rw [smul_comm]
    rfl
  · intro p hc a b ha hb hab
    have h₁ := Push.integrable_seminorm hH p hc
    have h₂ := Push.integrable_seminorm hi p hc
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀ h₁.aemeasurable.ennreal_ofReal ?_
    intro s hs _
    rw [← withDensity_apply (Wiener.star m a b) hs, Wiener.star_spec hm, Measure.conv, prod_withDensity₀ ha hb,
      Measure.map_apply measurable_add hs, withDensity_apply _ (measurable_add hs)]
    refine le_trans ?_ (lintegral_mono_ae (ae_restrict_of_ae hab))
    have hn₁ : 0 ≤ᵐ[m.restrict s] (fun k => p (H k)) :=
      ae_of_all _ fun _ => apply_nonneg p _
    have hn₂ : 0 ≤ᵐ[(m.prod m).restrict ((fun z => z.1 + z.2) ⁻¹' s)] (fun z => p (M z)) :=
      ae_of_all _ fun _ => apply_nonneg p _
    change _ ≤ ∫⁻ z in (fun z => z.1 + z.2) ⁻¹' s, ENNReal.ofReal (p (M z)) ∂m.prod m
    rw [← ofReal_integral_eq_lintegral_ofReal h₁.integrableOn hn₁,
      ← ofReal_integral_eq_lintegral_ofReal h₂.integrableOn hn₂]
    exact ENNReal.ofReal_le_ofReal (hp p hc s hs)


/-- Evaluation of the output at any vertical parameter is exactly the
complex convolution when evaluation intertwines the bilinear product. -/
theorem eval_product (B : E →L[ℂ] F →L[ℂ] G)
    (U : E →L[ℂ] ℂ) (V : F →L[ℂ] ℂ) (W : G →L[ℂ] ℂ)
    (he : ∀ u v, W (B u v) = U u * V v)
    (hf : Integrable f mixed) (hg : Integrable g mixed) (hh : Integrable h mixed)
    (heq : ∀ x, synth mixed h x = B (synth mixed f x) (synth mixed g x)) :
    (fun k => W (h k)) =ᵐ[mixed]
      ComplexStar.complexStar (fun k => U (f k)) (fun k => V (g k)) := by
  have hu := U.integrable_comp hf
  have hv := V.integrable_comp hg
  refine StarAlgebra.inverse_injective_ae (W.integrable_comp hh)
    (ComplexStar.integrable_complexStar hu hv) ?_
  funext x
  rw [ComplexStar.inverse_complexStar hu hv, ← synth_scalar, ← synth_scalar, ← synth_scalar,
    synth_map W hh, synth_map U hf, synth_map V hg, heq, he]


/-- Multiplication in a Banach algebra of profiles. This includes
the continuous profiles on either one or both vertical intervals. -/
theorem mul_product {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {u v : ℝ → A} (hm : (m ∗ m) ≪ m) (hu : Integrable u m) (hv : Integrable v m) :
    ∃ H : ℝ → A, Integrable H m ∧
      (∀ x, synth m H x = synth m u x * synth m v x) ∧
      (fun k => ENNReal.ofReal ‖H k‖) ≤ᵐ[m] Wiener.star m
        (fun k => ENNReal.ofReal ‖u k‖) (fun k => ENNReal.ofReal ‖v k‖) := by
  obtain ⟨H, hH, he, hp⟩ := product hm (ContinuousLinearMap.mul ℂ A) hu hv
  refine ⟨H, hH, he, hp (normSeminorm ℝ A) continuous_norm _ _
    hu.norm.aemeasurable.ennreal_ofReal hv.norm.aemeasurable.ennreal_ofReal ?_⟩
  refine ae_of_all _ fun z => ?_
  rw [← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_mul_le (u z.1) (v z.2))

/-- Full mixed-frequency product for continuous vertical profiles. The
supremum norm is taken before convolution of the input majorants. -/
theorem continuous_profiles {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {u v : ℝ → C(Y, ℂ)} (hu : Integrable u mixed) (hv : Integrable v mixed) :
    ∃ H : ℝ → C(Y, ℂ), Integrable H mixed ∧
      (∀ x, synth mixed H x = synth mixed u x * synth mixed v x) ∧
      ((fun k => ENNReal.ofReal ‖H k‖) ≤ᵐ[mixed] Wiener.star mixed
        (fun k => ENNReal.ofReal ‖u k‖) (fun k => ENNReal.ofReal ‖v k‖)) ∧
      (∀ y : Y, (fun k => H k y) =ᵐ[mixed]
        ComplexStar.complexStar (fun k => u k y) (fun k => v k y)) := by
  obtain ⟨H, hH, he, hb⟩ := mul_product Wiener.mixed_conv_ac hu hv
  refine ⟨H, hH, he, hb, ?_⟩
  intro y
  let T : C(Y, ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ y
  exact eval_product (ContinuousLinearMap.mul ℂ C(Y, ℂ)) T T T (fun _ _ => rfl) hu hv hH he

end GsqgSingular.Horizontal.StarProduct
