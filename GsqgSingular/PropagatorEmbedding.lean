module

public import GsqgSingular.PropagatorGenerator
public import GsqgSingular.GraphKernelBand
public import GsqgSingular.HyperplaneEquation

@[expose] public section

/-! # Passing from the graph Banach space to its spectral energy space

Both closed bands are retained, with the complex values at positive
and negative heights independent. The map to the Hilbert space is
injective, including on the endpoints, and has exactly the norm τ.
-/

noncomputable section
namespace GsqgSingular.Propagator.StripProfile

open Set MeasureTheory Filter Horizontal Horizontal.VerticalJet
open Hyperplane (FullGraph)
open Band (both density)
open scoped Real InnerProductSpace

variable {ε α : ℝ} {φ : ℝ → ℝ} {M : ℕ} (w : StripProfile α ε φ)

include w in
theorem memLp_value (u : Jet (domain ε) M) : MemLp (value 0 u) 2 (both (density φ)) := by
  let : IsProbabilityMeasure (density φ) := w.bump.probability
  let : IsFiniteMeasure (both (density φ)) := by unfold both; infer_instance
  exact MemLp.of_bound (GraphKernel.value_measurable 0 u).aestronglyMeasurable _
    (Eventually.of_forall fun t => value_le 0 u t)

def embedLinear (M : ℕ) : Jet (domain ε) M →ₗ[ℂ] FullGraph (density φ) where
  toFun u := (w.memLp_value u).toLp _
  map_add' u v := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun t => by
      simp only [value,map_add,rep_add])
  map_smul' c u := by
    rw [RingHom.id_apply,← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun t => by
      simp only [value,map_smul,rep_smul])

theorem embedLinear_ae (u : Jet (domain ε) M) :
    w.embedLinear M u =ᵐ[both (density φ)] value 0 u :=
  (w.memLp_value u).coeFn_toLp

theorem embedLinear_norm (u : Jet (domain ε) M) :
    ‖w.embedLinear M u‖ = GraphKernel.tau (signedProfile φ) (value 0 u) := by
  have h := w.memLp_value u
  have hi := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  have he : ‖w.embedLinear M u‖ ^ 2 = ∫ y, ‖value 0 u y‖^2 ∂both (density φ) := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
    exact integral_congr_ae ((w.embedLinear_ae u).mono fun _ hy => congrArg (fun z => ‖z‖^2) hy)
  exact ((Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt he)).trans
    (GraphKernel.signed_tau w.bump w.thin hi).2.symm

theorem embedLinear_bound (u : Jet (domain ε) M) :
    ‖w.embedLinear M u‖ ≤ √2 * ‖u‖ := by
  obtain ⟨Q,hQ⟩ := GraphKernel.signed_profileJet w.bump M
  have h := w.memLp_value u
  have hi := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  have hi' := (GraphKernel.signed_tau w.bump w.thin hi).1
  have hp : Integrable (fun y => ‖signedProfile φ y‖ * ‖u‖^2) :=
    (profile_integrable hQ).norm.mul_const _
  rw [w.embedLinear_norm,GraphKernel.tau,← Real.sqrt_sq (norm_nonneg u),← Real.sqrt_mul
    (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∫ y, ‖signedProfile φ y‖ * ‖u‖^2 := by
      refine integral_mono hi' hp ?_
      intro y
      dsimp only
      rw [mul_pow,Real.sq_sqrt (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        ((value_le _ _ _).trans (norm_component_le _ M 0 u)) 2) (norm_nonneg _)
    _ ≤ _ := by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (signedProfile_mass w.bump) (sq_nonneg _)

def embed (M : ℕ) : Jet (domain ε) M →L[ℂ] FullGraph (density φ) :=
  (w.embedLinear M).mkContinuous (√2) w.embedLinear_bound

theorem embed_norm (u : Jet (domain ε) M) :
    ‖w.embed M u‖ = GraphKernel.tau (signedProfile φ) (value 0 u) :=
  w.embedLinear_norm u

theorem embed_ae (u : Jet (domain ε) M) :
    w.embed M u =ᵐ[both (density φ)] value 0 u := w.embedLinear_ae u

theorem embed_injective (M : ℕ) : Function.Injective (w.embed M) := by
  intro u v h
  have he : value 0 u =ᵐ[both (density φ)] value 0 v :=
    (w.embed_ae u).symm.trans ((EventuallyEq.of_eq (congrArg (fun x : FullGraph (density φ) =>
      (x : ℝ → ℂ)) h)).trans (w.embed_ae v))
  have he' := GraphKernel.signed_eqOn w.bump w.width w.thin he
    (continuousOn_rep _ _) (continuousOn_rep _ _)
  obtain ⟨hl,hd⟩ := domain_geometry w.width w.thin
  apply coord_zero_injective _ _ hl hd
  apply ContinuousMap.ext
  intro y
  have h0 := he' y.property
  rw [value,value,Compactness.rep_of_mem _ y.property,Compactness.rep_of_mem _ y.property,
    component_eq _ _ (Nat.zero_le M)] at h0
  exact h0

include w in
theorem ae_domain : ∀ᵐ y ∂both (density φ), y ∈ domain ε := by
  apply Hyperplane.both_pair.mpr
  filter_upwards [w.bump.profile.strip] with y hy
  exact ⟨Or.inr hy,Or.inl ⟨by linarith only [hy.2],by linarith only [hy.1]⟩⟩

end GsqgSingular.Propagator.StripProfile
