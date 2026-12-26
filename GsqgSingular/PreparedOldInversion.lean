/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedOldTransform
public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

/-!
# Poisson inversion with the physical spacing

For an arbitrary positive mesh the samples synthesize the periodization.
The central-cell assertion imposes a strict no-overlap condition.
-/

noncomputable section
open MeasureTheory Set Filter Real Asymptotics
open scoped SchwartzMap FourierTransform ContDiff
namespace GsqgSingular.PreparedOld

variable {g : ℝ → ℂ} {h R : ℝ}

def phase (h : ℝ) (n : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (((h*n*x : ℝ) : ℂ)*Complex.I)

@[simp] theorem norm_phase (h : ℝ) (n : ℤ) (x : ℝ) :
    ‖phase h n x‖ = 1 := by
  simp [phase, Complex.norm_exp]

theorem phase_eq (hh : 0 < h) (n : ℤ) (x : ℝ) :
    phase h n x = AddCircle.fourier n ((x/(2*π/h) : ℝ) : UnitAddCircle) := by
  rw [phase, AddCircle.fourier_coe_apply]
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have hh' := Complex.ofReal_ne_zero.mpr hh.ne'
  congr 1
  push_cast
  field_simp

theorem sample_eq (hh : 0 < h) (g : ℝ → ℂ) (n : ℤ) :
    sample h g n = 𝓕 (fun t : ℝ => g ((2*π/h)*t)) (n:ℝ) := by
  have hp : 0 < 2*π/h := by positivity
  have e := Measure.integral_comp_mul_left (fun x : ℝ =>
    Complex.exp (-((h*n*x : ℝ):ℂ)*Complex.I) * g x) (2*π/h)
  rw [abs_of_pos (inv_pos.mpr hp), inv_div, Complex.real_smul] at e
  rw [sample, transform, ← e, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [smul_eq_mul]
  rw [← Complex.ofReal_neg]
  rw [show -2*π*t*n = -(h*n*(2*π/h*t)) by field_simp]

theorem sample_summable (hh : 0 < h) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    Summable (sample h g) := by
  have hp : 0 < 2*π/h := by positivity
  have hs : HasCompactSupport (fun t : ℝ => g ((2*π/h)*t)) := hc.comp_smul hp.ne'
  have hd : ContDiff ℝ ∞ (fun t : ℝ => g ((2*π/h)*t)) :=
    hg.comp (contDiff_const.mul contDiff_id)
  let F := hs.toSchwartzMap hd
  have hs' : Summable (fun n : ℤ => 𝓕 F (n:ℝ)) :=
    summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      (((𝓕 F).isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)
  exact hs'.congr fun n => (sample_eq hh g n).symm

theorem sample_periodization (hh : 0 < h) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (x : ℝ) :
    HasSum (fun n : ℤ => sample h g n * phase h n x)
      (∑' n : ℤ, g (x+n*(2*π/h))) := by
  have hp : 0 < 2*π/h := by positivity
  have hs : HasCompactSupport (fun t : ℝ => g ((2*π/h)*t)) := hc.comp_smul hp.ne'
  have hd : ContDiff ℝ ∞ (fun t : ℝ => g ((2*π/h)*t)) :=
    hg.comp (contDiff_const.mul contDiff_id)
  let F := hs.toSchwartzMap hd
  have hsum : Summable (fun n : ℤ => sample h g n * phase h n x) := by
    apply Summable.of_norm
    simpa only [norm_mul, norm_phase, mul_one] using (sample_summable hh hg hc).norm
  apply hsum.hasSum_iff.mpr
  calc
    _ = ∑' n : ℤ, 𝓕 F (n:ℝ) * AddCircle.fourier n ((x/(2*π/h) : ℝ) : UnitAddCircle) := by
      apply tsum_congr
      intro n
      rw [sample_eq hh, phase_eq hh]
      rfl
    _ = _ := by
      rw [← SchwartzMap.tsum_eq_tsum_fourier F]
      apply tsum_congr
      intro n
      change g (2*π/h * (x/(2*π/h)+n)) = g (x+n*(2*π/h))
      rw [mul_add, mul_div_cancel₀ x hp.ne', mul_comm _ (n:ℝ)]

theorem sample_inversion (hh : 0 < h) (hg : ContDiff ℝ ∞ g)
    (hs : Function.support g ⊆ Icc (-(2*R)) (2*R))
    (hp : 4*R < 2*π/h) {x : ℝ} (hx : |x| ≤ 2*R) :
    HasSum (fun n : ℤ => sample h g n * phase h n x) (g x) := by
  have hc := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs
  have he : ∑' n : ℤ, g (x+n*(2*π/h)) = g x := by
    rw [tsum_eq_single (0 : ℤ)]
    · simp
    intro n hn
    by_contra hne
    have harg := abs_le.mpr (hs hne)
    have hπ : 0 < 2*π/h := by positivity
    have hn' : 1 ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have htri := abs_sub (x+n*(2*π/h)) x
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hπ] at htri
    linarith [mul_le_mul_of_nonneg_right hn' hπ.le]
  simpa only [he] using sample_periodization hh hg hc x

end GsqgSingular.PreparedOld
