/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphBump
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-!
# Fourier bounds before sampling

We use angular frequency throughout. Integration by parts is on the real
line. Compact support supplies integrability at each derivative order.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff
namespace GsqgSingular.LateGraph

def wave (k x : ℝ) : ℂ := Complex.exp (↑(k*x) * Complex.I)

theorem wave_norm (k x : ℝ) : ‖wave k x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem wave_add (k x y : ℝ) : wave k (x+y) = wave k x * wave k y := by
  rw [wave, wave, wave, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem wave_deriv (k x : ℝ) :
    HasDerivAt (wave k) ((k:ℂ) * Complex.I * wave k x) x := by
  have h := ((((hasDerivAt_id' x).const_mul k).ofReal_comp).mul_const Complex.I).cexp
  refine h.congr_deriv ?_
  rw [mul_one, mul_comm]
  rfl

def transform (f : ℝ → ℝ) (k : ℝ) := ∫ x, wave k x * (f x : ℂ)

theorem wave_integrable {f : ℝ → ℝ} (hf : Integrable f) (k : ℝ) :
    Integrable (fun x => wave k x * (f x : ℂ)) :=
  hf.ofReal.bdd_mul (by unfold wave; fun_prop) (ae_of_all _ fun x => (wave_norm k x).le)

theorem transform_ibp {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (hd : ∀ x, HasDerivAt f (g x) x) (k : ℝ) :
    ‖transform g k‖ = |k| * ‖transform f k‖ := by
  have hi : Integrable ((fun x => (k:ℂ)*Complex.I*wave k x) * fun x => (f x:ℂ)) := by
    simp only [Pi.mul_def, mul_assoc]
    exact ((wave_integrable hf k).const_mul Complex.I).const_mul _
  have he := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := wave k) (u' := fun x => (k:ℂ)*Complex.I*wave k x)
    (v := fun x => (f x:ℂ)) (v' := fun x => (g x:ℂ))
    (fun x _ => wave_deriv k x) (fun x _ => (hd x).ofReal_comp)
    (wave_integrable hg k) hi (wave_integrable hf k)
  unfold transform
  rw [he, norm_neg]
  simp only [mul_assoc, integral_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, one_mul]

theorem transform_shift (f : ℝ → ℝ) (k a : ℝ) :
    transform (fun x => f (x+a)) k = wave k (-a) * transform f k := by
  unfold transform
  rw [← integral_add_right_eq_self (fun x => wave k x * (f x:ℂ)) a, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => by
    dsimp only
    rw [← mul_assoc, ← wave_add, show -a+(x+a) = x by ring])

theorem transform_support {f : ℝ → ℝ} {r A : ℝ}
    (hr : 0 ≤ r) (hs : Function.support f ⊆ Icc (-r) r)
    (ha : ∀ x, |f x| ≤ A) (k : ℝ) : ‖transform f k‖ ≤ A * (2*r) := by
  have hz : ∀ x, x ∉ Icc (-r) r → wave k x * (f x:ℂ) = 0 := by
    intro x hx
    have he : f x = 0 := Classical.byContradiction fun hn => hx (hs hn)
    simp [he]
  have hm : volume.real (Icc (-r) r) = 2*r := by
    rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [transform, ← setIntegral_eq_integral_of_forall_compl_eq_zero hz, ← hm]
  refine norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top (fun x _ => ?_)
  rw [norm_mul, wave_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact ha x

theorem bump_iterated_support (n : ℕ) :
    tsupport (iteratedDeriv n bump) ⊆ Icc (-(1/8:ℝ)) (1/8) := by
  induction n with
  | zero =>
    rw [iteratedDeriv_zero]
    exact closure_minimal (fun _ hx => abs_le.mp (bump_active hx).le) isClosed_Icc
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

theorem bump_iterated_integrable (n : ℕ) : Integrable (iteratedDeriv n bump) :=
  (bump_smooth.continuous_iteratedDeriv n (by simp)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (subset_closure.trans (bump_iterated_support n)))

theorem bump_transform_order (n : ℕ) (k : ℝ) :
    ‖transform (iteratedDeriv n bump) k‖ = |k|^n * ‖transform bump k‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hd (x : ℝ) :
        HasDerivAt (iteratedDeriv n bump) (iteratedDeriv (n+1) bump x) x := by
      rw [iteratedDeriv_succ]
      exact (bump_smooth.differentiable_iteratedDeriv n (by simp) x).hasDerivAt
    rw [transform_ibp (bump_iterated_integrable n) (bump_iterated_integrable (n+1)) hd,
      ih, pow_succ', mul_assoc]

theorem bump_transform_moments :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ (n : ℕ) (k : ℝ),
      |k|^n * ‖transform bump k‖ ≤ A * B^n * (n.factorial:ℝ)^2 := by
  obtain ⟨_,A,B,hA,hB,h⟩ := bump_gevrey
  refine ⟨A,B,hA,hB,fun n k => ?_⟩
  rw [← bump_transform_order]
  have hh (x : ℝ) : |iteratedDeriv n bump x| ≤ A * B^n * (n.factorial:ℝ)^2 := by
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs,
      PV.Convolution.Growth.weight] using h n x (mem_univ _)
  exact (transform_support (by norm_num) (subset_closure.trans (bump_iterated_support n))
    hh k).trans (mul_le_of_le_one_right (by positivity) (by norm_num))

theorem window_transform_zero_bound {M : ℝ} (hM : 1 ≤ M) (k : ℝ) :
    ‖transform (window M) k‖ ≤ 3*M := by
  have hM' := zero_le_one.trans hM
  have hh (x : ℝ) : |window M x| ≤ 1 := by
    rw [abs_of_nonneg (window_range hM' x).1]
    exact (window_range hM' x).2
  exact (transform_support (by positivity) (window_support hM') hh k).trans (by linarith)

theorem window_transform_order {M : ℝ} (hM : 0 ≤ M) (k : ℝ) :
    |k| * ‖transform (window M) k‖ ≤ 2 * ‖transform bump k‖ := by
  have hf : Integrable (window M) := (window_smooth M).continuous.integrable_of_hasCompactSupport (window_compact hM)
  have hp : Integrable (fun x => bump (x+M)) := bump_integrable.comp_add_right M
  have hn : Integrable (fun x => bump (x-M)) := by
    simpa only [sub_eq_add_neg] using bump_integrable.comp_add_right (-M)
  rw [← transform_ibp hf (hp.sub hn) (window_deriv M)]
  have he : transform ((fun x => bump (x+M)) - fun x => bump (x-M)) k =
      transform (fun x => bump (x+M)) k - transform (fun x => bump (x-M)) k := by
    simp only [transform, Pi.sub_apply, Complex.ofReal_sub, mul_sub]
    exact integral_sub (wave_integrable hp k) (wave_integrable hn k)
  rw [he, show (fun x => bump (x-M)) = fun x => bump (x+ -M) by simp [sub_eq_add_neg],
    transform_shift, transform_shift]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, wave_norm, wave_norm, one_mul, two_mul]

end GsqgSingular.LateGraph
