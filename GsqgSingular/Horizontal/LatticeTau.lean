/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.GraphOperator
public import GsqgSingular.GraphKernelSchur
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-!
# The profile-weighted free norm as an L² observation

The signed profile q contributes the square root of its absolute value.
Values of a representative off the compact bands are immaterial.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 640000
open Set MeasureTheory
open scoped ComplexConjugate
namespace GsqgSingular.Horizontal.Capped
open VerticalJet GraphKernel

variable {E : Set ℝ} [CompactSpace E] {m : ℕ} {q : ℝ → ℂ} {Q : ℝ}

def subvolume (E : Set ℝ) : Measure E := (volume : Measure ℝ).comap ((↑) : E → ℝ)

theorem volume_finite (E : Set ℝ) [CompactSpace E] :
    IsFiniteMeasure (subvolume E) := by
  have hc : IsCompact E := isCompact_iff_compactSpace.mpr inferInstance
  refine ⟨?_⟩
  unfold subvolume
  rw [(MeasurableEmbedding.subtypeVal hc.measurableSet).comap_apply, image_univ, Subtype.range_coe]
  exact hc.measure_lt_top

def profileRoot (h : Profile E q Q) : C(E, ℂ) :=
  ⟨fun y => ↑(Real.sqrt ‖q y‖),
    Complex.continuous_ofReal.comp ((h.continuous.comp continuous_subtypeVal).norm.sqrt)⟩

def tauMap (h : Profile E q Q) (m : ℕ) : Jet E m →L[ℂ] Lp ℂ 2 (subvolume E) :=
  letI := volume_finite E
  (ContinuousMap.toLp 2 (subvolume E) ℂ).comp
    (((ContinuousLinearMap.mul ℂ C(E, ℂ)) (profileRoot h)).comp (component E m 0))

theorem tauMap_norm_rep (h : Profile E q Q) (u : Jet E m) (a : ℝ → ℂ)
    (ha : ∀ y : E, component E m 0 u y = a y) :
    ‖tauMap h m u‖ = tau q a := by
  let _ := volume_finite E
  have hc : IsCompact E := isCompact_iff_compactSpace.mpr inferInstance
  let v := profileRoot h * component E m 0 u
  have he (y : E) : v y * conj (v y) = ↑(‖q y‖ * ‖a y‖^2) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hy : v y = (↑(Real.sqrt ‖q y‖) : ℂ) * a y :=
      congrArg ((↑(Real.sqrt ‖q y‖) : ℂ) * ·) (ha y)
    rw [hy, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (norm_nonneg _)]
  have hsq := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (ContinuousMap.toLp 2 (subvolume E) ℂ v)
  rw [MeasureTheory.ContinuousMap.inner_toLp] at hsq
  change (∫ y, v y * conj (v y) ∂subvolume E) =
    (↑‖ContinuousMap.toLp 2 (subvolume E) ℂ v‖ : ℂ)^2 at hsq
  rw [← Complex.ofReal_pow] at hsq
  simp_rw [he] at hsq
  rw [integral_complex_ofReal] at hsq
  rw [tau_eq_on h a, ← integral_subtype_comap hc.measurableSet]
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans
    (congrArg Real.sqrt (Complex.ofReal_injective hsq).symm)

theorem tauMap_norm (h : Profile E q Q) (u : Jet E m) :
    ‖tauMap h m u‖ = tau q (value 0 u) :=
  tauMap_norm_rep h u _ fun y => (Compactness.rep_of_mem _ y.property).symm

end GsqgSingular.Horizontal.Capped
