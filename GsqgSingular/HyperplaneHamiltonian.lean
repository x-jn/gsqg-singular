module

public import GsqgSingular.HyperplaneGraphProjection

@[expose] public section

/-!
# Hamiltonian form of the original integral graph equation

The operator is conjugated by a scaled isometry. Its norm therefore
agrees with the norm on a single real copy. The graph quadratic
form carries a factor 1/2 because its inner product integrates over
both strips. At nonzero frequencies the graph Hamiltonian is also
identified with the original singular integral formula.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open Set MeasureTheory Filter
open Band (Scales Profile Space graphRow graphAction both)

variable {ν : Measure ℝ} {q R ε k B : ℝ}

theorem graphProjection_norm (s : Scales q R ε) (p : Profile ε ν)
    (P : Graph ν →L[ℝ] Graph ν) : ‖graphProjection s p P‖ = ‖P‖ := by
  have hs : 0 < Real.sqrt 2 := by positivity
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
    intro f
    obtain ⟨X,rfl⟩ := (graphEquiv s p).surjective f
    rw [graphProjection_apply,graphEquiv_norm,graphEquiv_norm,mul_left_comm ‖P‖]
    exact mul_le_mul_of_nonneg_left ((block P P).le_of_opNorm_le
      (block_norm le_rfl le_rfl) X) hs.le
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
    intro x
    have h := (graphProjection s p P).le_opNorm (graphMap s p x)
    rw [graphProjection_real,graphMap_norm,graphMap_norm,mul_left_comm ‖graphProjection s p P‖] at h
    exact le_of_mul_le_mul_left h hs

theorem energy_norm_sq (s : Scales q R ε) (p : Profile ε ν) (f : FullGraph ν) :
    ‖(graphEquiv s p).symm f‖ ^ 2 = ‖f‖ ^ 2 / 2 := by
  obtain ⟨X,rfl⟩ := (graphEquiv s p).surjective f
  rw [ContinuousLinearEquiv.symm_apply_apply,graphEquiv_norm,mul_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

variable [IsProbabilityMeasure ν]

def graphHamiltonian (s : Scales q R ε) (p : Profile ε ν) (k B : ℝ) :
    FullGraph ν →L[ℝ] FullGraph ν :=
  graphProjection s p (diagonal s p k B)

def graphForm (s : Scales q R ε) (p : Profile ε ν) (k B : ℝ) (f : FullGraph ν) :=
  (inner ℂ f (graphHamiltonian s p k B f)).re / 2

theorem graphOperator_norm (s : Scales q R ε) (p : Profile ε ν) (k B : ℝ) :
    ‖graphOperator s p k B‖ = ‖atFrequency s p k B‖ :=
  graphProjection_norm s p (atFrequency s p k B)

theorem graphHamiltonian_norm (s : Scales q R ε) (p : Profile ε ν) (k B : ℝ) :
    ‖graphHamiltonian s p k B‖ = ‖diagonal s p k B‖ :=
  graphProjection_norm s p (diagonal s p k B)

theorem graphOperator_factor (s : Scales q R ε) (p : Profile ε ν) (k B : ℝ) (f : FullGraph ν) :
    graphOperator s p k B f = (-Complex.I * (k:ℂ)) • graphFlat s p (graphHamiltonian s p k B f) := by
  obtain ⟨X,rfl⟩ := (graphEquiv s p).surjective f
  rw [graphOperator_apply,graphHamiltonian,graphProjection_apply,graphFlat_apply,smul_smul]
  have he : -Complex.I * (k:ℂ) * Complex.I = k := by
    rw [neg_mul,neg_mul,mul_right_comm,Complex.I_mul_I,neg_one_mul,neg_neg]
  rw [he]
  have ht (g : FullGraph ν) : (k:ℂ) • g = k • g :=
    (RCLike.real_smul_eq_coe_smul (K := ℂ) k g).symm
  rw [ht,← map_smul]
  rfl

theorem graphHamiltonian_ae (s : Scales q R ε) (p : Profile ε ν) (hk : k ≠ 0)
    (B : ℝ) (f : FullGraph ν) :
    ∀ᵐ z ∂both ν, Integrable (graphRow q k f z) (both ν) ∧
      (Real.sign z : ℂ) * (graphHamiltonian s p k B f) z =
        ((Band.U ν q z + B*z : ℝ) : ℂ) * f z - ∫ y, graphRow q k f z y ∂both ν := by
  let H := graphHamiltonian s p k B
  filter_upwards [graphOperator_ae s p k B f,
    Lp.coeFn_smul (-Complex.I * (k:ℂ)) (graphFlat s p (H f)),
    graphFlat_ae s p (H f)] with z hz hs he
  obtain ⟨hi,ha⟩ := hz
  rw [graphOperator_factor,hs,Pi.smul_apply,smul_eq_mul,he,graphAction] at ha
  refine ⟨hi,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hk))
  rw [ha]
  ring

theorem graphForm_eq (s : Scales q R ε) (p : Profile ε ν) (k B : ℝ) (f : FullGraph ν) :
    graphForm s p k B f = energy (block (diagonal s p k B) (diagonal s p k B))
      ((graphEquiv s p).symm f) := by
  obtain ⟨X,rfl⟩ := (graphEquiv s p).surjective f
  rw [graphForm,graphHamiltonian,graphProjection_apply,graphEquiv_inner_re,
    ContinuousLinearEquiv.symm_apply_apply,energy]
  ring

theorem graphHamiltonian_pairing (s : Scales q R ε) (p : Profile ε ν) (k B : ℝ)
    (f g : FullGraph ν) :
    (inner ℂ (graphHamiltonian s p k B f) g).re =
      2 * inner ℝ (block (diagonal s p k B) (diagonal s p k B) ((graphEquiv s p).symm f))
        ((graphEquiv s p).symm g) := by
  obtain ⟨X,rfl⟩ := (graphEquiv s p).surjective f
  obtain ⟨Y,rfl⟩ := (graphEquiv s p).surjective g
  rw [graphHamiltonian,graphProjection_apply,graphEquiv_inner_re,
    ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]

end GsqgSingular.Hyperplane
