/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedOldInversion
public import GsqgSingular.PreparedOldSlice
public import GsqgSingular.PVCommutator
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
# Smooth cutoff and exact low-mode operations

The sum is defined on the whole integer lattice. A single finite window
works for all spacings with a given positive lower bound.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff ComplexConjugate Topology
namespace GsqgSingular.PreparedOld

variable {Ξ h h₀ R : ℝ} {g : ℝ → ℂ}

def window (Ξ ξ : ℝ) : ℝ := PV.Convolution.taper (ξ / (2*Ξ))

theorem window_even (Ξ ξ : ℝ) : window Ξ (-ξ) = window Ξ ξ := by
  rw [window, window, neg_div, PV.Convolution.taper_even]

theorem window_smooth (Ξ : ℝ) : ContDiff ℝ ∞ (window Ξ) :=
  PV.Convolution.taper_smooth.comp (contDiff_id.div_const _)

theorem window_range (Ξ ξ : ℝ) : window Ξ ξ ∈ Icc (0:ℝ) 1 :=
  PV.Convolution.taper_mem _

theorem window_in (hΞ : 0 < Ξ) {ξ : ℝ} (hx : |ξ| ≤ Ξ) : window Ξ ξ = 1 := by
  apply PV.Convolution.taper_one
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < 2*Ξ by positivity),
    div_le_iff₀ (by positivity)]
  linarith

theorem window_out (hΞ : 0 < Ξ) {ξ : ℝ} (hx : 2*Ξ ≤ |ξ|) : window Ξ ξ = 0 := by
  apply PV.Convolution.taper_zero
  rwa [Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < 2*Ξ by positivity),
    one_le_div (by positivity)]

def modes (Ξ h₀ : ℝ) := Finset.Icc (-(⌈2*Ξ/h₀⌉₊ : ℤ)) (⌈2*Ξ/h₀⌉₊ : ℤ)

theorem mem_modes (hh₀ : 0 < h₀) (hh : h₀ ≤ h) {n : ℤ} (hn : |h*n| ≤ 2*Ξ) :
    n ∈ modes Ξ h₀ := by
  rw [abs_mul,abs_of_pos (hh₀.trans_le hh)] at hn
  have hv : |(n:ℝ)| ≤ (⌈2*Ξ/h₀⌉₊ : ℝ) :=
    le_trans ((le_div_iff₀' hh₀).mpr
      ((mul_le_mul_of_nonneg_right hh (abs_nonneg _)).trans hn)) (Nat.le_ceil _)
  rw [modes,Finset.mem_Icc,← abs_le]
  exact_mod_cast hv

theorem window_zero (hΞ : 0 < Ξ) (hh₀ : 0 < h₀) (hh : h₀ ≤ h)
    {n : ℤ} (hn : n ∉ modes Ξ h₀) : window Ξ (h*n) = 0 :=
  window_out hΞ (not_le.mp (fun ht => hn (mem_modes hh₀ hh ht))).le

theorem phase_deriv (h : ℝ) (n : ℤ) (x : ℝ) :
    HasDerivAt (phase h n) (phase h n x * (((h*n:ℝ):ℂ)*Complex.I)) x := by
  have he : HasDerivAt (fun t => h*n*t) (h*n) x := by
    simpa using ((hasDerivAt_id' x).const_mul (h*n))
  exact (he.ofReal_comp.mul_const Complex.I).cexp

theorem phase_periodic (hh : 0 < h) (n : ℤ) : Function.Periodic (phase h n) (2*π/h) := by
  intro x
  rw [phase,phase,show (((h*n*(x+2*π/h) : ℝ):ℂ)*Complex.I) =
      ((h*n*x : ℝ):ℂ)*Complex.I + n*(2*π*Complex.I) by
      have hh' := Complex.ofReal_ne_zero.mpr hh.ne'
      push_cast
      field_simp,
    Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

def cut (Ξ h : ℝ) (g : ℝ → ℂ) (n : ℤ) : ℂ :=
  (window Ξ (h*n) : ℂ) * sample h g n

def low (Ξ h : ℝ) (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑' n : ℤ, cut Ξ h g n * phase h n x

theorem cut_zero (hΞ : 0 < Ξ) {n : ℤ} (hn : 2*Ξ ≤ |h*n|) : cut Ξ h g n = 0 := by
  rw [cut, window_out hΞ hn,Complex.ofReal_zero,zero_mul]

theorem cut_bound (Ξ h : ℝ) (g : ℝ → ℂ) (n : ℤ) :
    ‖cut Ξ h g n‖ ≤ ‖sample h g n‖ := by
  rw [cut,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (window_range _ _).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (window_range _ _).2

theorem cut_deriv (hs : Slice R g) (Ξ h : ℝ) (n : ℤ) :
    cut Ξ h (deriv g) n = (((h*n:ℝ):ℂ)*Complex.I) * cut Ξ h g n := by
  have hd := sample_iteratedDeriv hs.smooth hs.int 1 h n
  rw [iteratedDeriv_one,pow_one] at hd
  rw [cut,cut,hd,mul_left_comm]

theorem low_eq_sum (hΞ : 0 < Ξ) (hh₀ : 0 < h₀) (hh : h₀ ≤ h)
    (g : ℝ → ℂ) (x : ℝ) :
    low Ξ h g x = ∑ n ∈ modes Ξ h₀, cut Ξ h g n * phase h n x := by
  refine tsum_eq_sum (s := modes Ξ h₀) (fun n hn => ?_)
  simp [cut,window_zero hΞ hh₀ hh hn]

theorem low_hasSum (hΞ : 0 < Ξ) (hh : 0 < h) (g : ℝ → ℂ) (x : ℝ) :
    HasSum (fun n : ℤ => cut Ξ h g n * phase h n x) (low Ξ h g x) := by
  rw [low_eq_sum hΞ hh le_rfl]
  exact hasSum_sum_of_ne_finset_zero fun n hn => by
    simp [cut,window_zero hΞ hh le_rfl hn]

theorem low_deriv (hΞ : 0 < Ξ) (hh : 0 < h) (hs : Slice R g) (x : ℝ) :
    HasDerivAt (low Ξ h g) (low Ξ h (deriv g) x) x := by
  rw [show low Ξ h g = _ from funext (low_eq_sum hΞ hh le_rfl g),
    low_eq_sum hΞ hh le_rfl]
  apply HasDerivAt.fun_sum
  intro n _
  rw [cut_deriv hs]
  convert (phase_deriv h n x).const_mul (cut Ξ h g n) using 1
  ring

theorem low_smooth (hΞ : 0 < Ξ) (hh : 0 < h) (g : ℝ → ℂ) :
    ContDiff ℝ ∞ (low Ξ h g) := by
  rw [show low Ξ h g = _ from funext (low_eq_sum hΞ hh le_rfl g)]
  apply ContDiff.sum
  intro n _
  have he : ContDiff ℝ ∞ (fun x : ℝ => ((h*n*x:ℝ):ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
  exact contDiff_const.mul (he.mul contDiff_const).cexp

theorem low_periodic (hh : 0 < h) (Ξ : ℝ) (g : ℝ → ℂ) :
    Function.Periodic (low Ξ h g) (2*π/h) := by
  intro x
  exact tsum_congr fun n => congrArg (cut Ξ h g n * ·) (phase_periodic hh n x)

theorem low_conj (Ξ h : ℝ) (g : ℝ → ℂ) (x : ℝ) :
    conj (low Ξ h g x) = low Ξ h (fun t => conj (g t)) x := by
  rw [low,Complex.conj_tsum,low,← (Equiv.neg ℤ).tsum_eq
    (fun n => cut Ξ h (fun t => conj (g t)) n * phase h n x)]
  apply tsum_congr
  intro n
  simp [cut,phase,sample_conj,window_even,← Complex.exp_conj]

theorem low_flip (Ξ h : ℝ) (g : ℝ → ℂ) (x : ℝ) :
    low Ξ h g (-x) = low Ξ h (fun t => g (-t)) x := by
  rw [low,low,← (Equiv.neg ℤ).tsum_eq (fun n => cut Ξ h g n * phase h n (-x))]
  apply tsum_congr
  intro n
  simp [cut,phase,sample_flip,window_even]

theorem sample_mul (h : ℝ) (g : ℝ → ℂ) (a : ℂ) (n : ℤ) :
    sample h (fun t => a * g t) n = a * sample h g n := by
  rw [sample,sample,transform,transform,mul_left_comm a,← integral_const_mul a]
  refine congrArg (fun t : ℂ => ((h/(2*π):ℝ):ℂ) * t) ?_
  apply integral_congr_ae
  filter_upwards with t
  exact mul_left_comm _ a (g t)

theorem low_mul (Ξ h : ℝ) (a : ℂ) (g : ℝ → ℂ) (x : ℝ) :
    low Ξ h (fun t => a * g t) x = a * low Ξ h g x := by
  rw [low,low,← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [cut,cut,sample_mul]
  ring

end GsqgSingular.PreparedOld
