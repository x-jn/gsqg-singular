/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/DatumScale.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0. -/
module

public import GsqgSingular.Rescale
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
public import Mathlib.MeasureTheory.Integral.IntegrableOn

@[expose] public section

/-!
# Positive amplitude and time scaling

This proves the scaling assertion after `in:main` and the identity `co:scaling`.
We work directly with the weighted Fourier series and with the
nonnegative integral. In particular the change of variables remains valid
at a finite maximal endpoint where the integral is infinite.
-/

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace GsqgSingular.DatumScale

variable {a : ℝ} {f : Field}

theorem mean_smul (a : ℝ) (f : Field) : mean (a • f) = a * mean f := by
  simp only [mean, Pi.smul_apply, smul_eq_mul, integral_const_mul]
  exact mul_left_comm _ _ _

/-- Positive amplitude scaling preserves all the requirements on the *same*
datum. -/
theorem datum (_ha : 0 < a) (h : Datum f) : Datum (a • f) where
  regular := ⟨h.regular.1.const_smul a,
    fun x k => by simp only [Pi.smul_apply, h.regular.2 x k]⟩
  mean_zero := by rw [mean_smul, h.mean_zero, mul_zero]
/-- Change of variables for the half-open time interval. The time map is
a measurable equivalence, so this equality holds for every nonnegative
extended-valued integrand, without a measurability or finiteness premise. -/
theorem lintegral_scale (ha : 0 < a) (g : ℝ → ℝ≥0∞) (T : ℝ) :
    (∫⁻ t in Ico 0 (T / a), ENNReal.ofReal a * g (a * t)) = ∫⁻ s in Ico 0 T, g s := by
  have h := Real.smul_map_volume_mul_left ha.ne'
  rw [abs_of_pos ha] at h
  conv_rhs => rw [← h]
  rw [setLIntegral_smul_measure, smul_eq_mul, Measure.restrict_map
    (measurable_const_mul a) measurableSet_Ico, preimage_const_mul_Ico₀ 0 T ha, zero_div,
    (measurableEmbedding_mulLeft₀ ha.ne').lintegral_map,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

theorem wiener_smul (ha : 0 < a) (α : ℝ) (f : Field) :
    wiener α (a • f) = ENNReal.ofReal a * wiener α f := by
  rw [wiener, wiener, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro k
  by_cases hk : k = 0
  · simp [hk]
  simp only [ite_eq_right hk, Rescale.fourier_smul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos ha, ← ENNReal.ofReal_mul ha.le]
  congr 1
  ring

theorem diverges_iff (ha : 0 < a) (α : ℝ) (θ : Path) (T : ℝ) :
    Diverges α (fun t => a • θ (a * t)) (T / a) ↔ Diverges α θ T := by
  unfold Diverges
  simp only [wiener_smul ha]
  rw [lintegral_scale ha (fun s => wiener α (θ s)) T]

end GsqgSingular.DatumScale
