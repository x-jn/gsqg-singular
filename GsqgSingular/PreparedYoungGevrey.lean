/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungBudget
public import GsqgSingular.PreparedYoungKernel
public import GsqgSingular.PreparedOldTransform

@[expose] public section

/-!
# Gevrey estimate for the actual horizontal sample kernel

All constants are selected from the proven bounds for the explicit taper.
They do not depend on the strip width, mesh, harmonic or vertical argument.
-/

noncomputable section
open Set Real Filter MeasureTheory
open scoped Topology ContDiff

namespace GsqgSingular.PreparedYoung
open PV.Convolution (taper taper_mem taper_smooth taper_zero)
open PreparedOld (sample)

variable {α d : ℝ} {v : ℂ}

def cut (d x : ℝ) : ℂ := taper (d⁻¹*x)

def line (α d : ℝ) (v : ℂ) : ℝ → ℂ := cut d * row α v

theorem cut_smooth (d : ℝ) : ContDiff ℝ ∞ (cut d) :=
  Complex.ofRealCLM.contDiff.comp
    (taper_smooth.comp (show ContDiff ℝ ∞ (fun t : ℝ => d⁻¹*t) by fun_prop))

theorem line_smooth (α d : ℝ) (hv : separated v) : ContDiff ℝ ∞ (line α d v) :=
  (cut_smooth d).mul (row_smooth α hv)

theorem cut_zero (hd : 0 < d) {x : ℝ} (hx : d ≤ |x|) : cut d x = 0 := by
  have hp : 1 ≤ ‖d⁻¹*x‖ := by
    rw [Real.norm_eq_abs,abs_mul,abs_inv,abs_of_pos hd,le_inv_mul_iff₀ hd,mul_one]
    exact hx
  rw [cut,taper_zero hp,Complex.ofReal_zero]

theorem line_zero (α : ℝ) (hd : 0 < d) {x : ℝ} (hx : d ≤ |x|) (v : ℂ) :
    line α d v x = 0 := by
  rw [line,Pi.mul_apply,cut_zero hd hx,zero_mul]

theorem line_bound (ha : 1 < α) (hb : α < 2) (d : ℝ)
    (hv : separated v) (x : ℝ) : ‖line α d v x‖ ≤ envelope α x := by
  rw [line,Pi.mul_apply,norm_mul,cut,Complex.norm_real,Real.norm_of_nonneg (taper_mem _).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (taper_mem _).2).trans (row_bound ha hb hv x)

private theorem ofReal_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    iteratedDeriv n (fun t => (f t:ℂ)) = fun t => (↑(iteratedDeriv n f t) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    funext x
    rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
    exact (hf.differentiable_iteratedDeriv n (by simp) x).hasDerivAt.ofReal_comp.deriv

theorem taper_growth :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ n : ℕ, ∀ x : ℝ,
      |iteratedDeriv n taper x| ≤ A * B^n * (n.factorial:ℝ)^2 := by
  obtain ⟨_,A,B,hA,hB,h⟩ := PV.Convolution.Growth.taper_gevrey
  refine ⟨A,B,hA,hB,fun n x => ?_⟩
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs,
    PV.Convolution.Growth.weight] using h n x (mem_univ _)

def cutSize : ℝ := taper_growth.choose
def cutRate : ℝ := taper_growth.choose_spec.choose

theorem cutSize_pos : 0 < cutSize := taper_growth.choose_spec.choose_spec.1
theorem cutRate_pos : 0 < cutRate := taper_growth.choose_spec.choose_spec.2.1

theorem cut_bound (hd : 0 < d) (n : ℕ) (x : ℝ) :
    ‖iteratedDeriv n (cut d) x‖ ≤ cutSize * ((cutRate/d)^n * (n.factorial:ℝ)^2) := by
  have hs : ContDiff ℝ ∞ (fun t : ℝ => taper (d⁻¹*t)) :=
    taper_smooth.comp (show ContDiff ℝ ∞ (fun t : ℝ => d⁻¹*t) by fun_prop)
  have hc : ContDiff ℝ n taper := taper_smooth.of_le (by simp)
  unfold cut
  rw [ofReal_deriv hs,Complex.norm_real,Real.norm_eq_abs,
    iteratedDeriv_comp_const_mul hc d⁻¹,abs_mul,abs_pow,abs_inv,abs_of_pos hd]
  have he : |iteratedDeriv n taper (d⁻¹*x)| ≤ cutSize * cutRate^n * (n.factorial:ℝ)^2 :=
    taper_growth.choose_spec.choose_spec.2.2 _ _
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq
    (by rw [div_pow, inv_pow]; ring)

theorem line_deriv (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hv : separated v) (n : ℕ) (x : ℝ) :
    ‖iteratedDeriv n (line α d v) x‖ ≤
      envelope α x * (cutSize * cost cutRate d n) := by
  have h₁ : ContDiff ℝ n (cut d) := (cut_smooth d).of_le (by simp)
  have h₂ : ContDiff ℝ n (row α v) := (row_smooth α hv).of_le (by simp)
  have hp := (envelope_pos ha hb x).le
  have hq := cutSize_pos.le
  rw [line,iteratedDeriv_mul h₁.contDiffAt h₂.contDiffAt]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (g:=fun _ => envelope α x * cutSize * (topRate cutRate d n ^ n * n.factorial)) ?_).trans_eq ?_)
  · intro i hi
    have hj : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [norm_mul,norm_mul,Complex.norm_natCast]
    have h := mul_le_mul_of_nonneg_left (cut_bound hd i x) (Nat.cast_nonneg (α:=ℝ) (n.choose i))
    refine (mul_le_mul h (row_deriv ha hb hv (n-i) x) (norm_nonneg _)
      (le_trans (by positivity) h)).trans ?_
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_left (leibniz_cost cutRate_pos hd hj) (mul_nonneg hp hq))
  · rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,cost,Nat.cast_add,Nat.cast_one]
    ring

theorem line_integrable (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hv : separated v) (n : ℕ) : Integrable (iteratedDeriv n (line α d v)) :=
  ((envelope_mass ha).1.mul_const (cutSize * cost cutRate d n)).mono'
    ((line_smooth α d hv).continuous_iteratedDeriv n (by simp)).aestronglyMeasurable
    (Eventually.of_forall (line_deriv ha hb hd hv n))

theorem line_mass (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hv : separated v) (n : ℕ) :
    (∫ x, ‖iteratedDeriv n (line α d v) x‖) ≤
      massBound α * (cutSize * cost cutRate d n) := by
  obtain ⟨hi,he⟩ := envelope_mass ha
  exact (integral_mono (line_integrable ha hb hd hv n).norm
    (hi.mul_const _) (line_deriv ha hb hd hv n)).trans_eq (by rw [integral_mul_const,he])

def c₀ : ℝ := decayRate cutRate

def price (α : ℝ) : ℝ := (2*π)⁻¹ * massBound α * cutSize * (3 * exp 2)

theorem c₀_pos : 0 < c₀ := decayRate_pos cutRate_pos

theorem price_pos (ha : 1 < α) (hb : α < 2) : 0 < price α := by
  have := massBound_pos ha hb
  have := cutSize_pos
  unfold price
  positivity

theorem sample_line (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hv : separated v) {h : ℝ} (hh : 0 ≤ h) (n : ℤ) :
    ‖sample h (line α d v) n‖ ≤ price α * h * decay c₀ d |h*n| := by
  have hp := massBound_pos ha hb
  have hq := cutSize_pos
  have hA : 0 ≤ h/(2*π) * massBound α * cutSize := by positivity
  have hi := line_integrable ha hb hd hv
  have hg (i : ℕ) := PreparedOld.sample_decay hh (line_smooth α d hv) hi i n
  refine (optimized_decay hA cutRate_pos hd (abs_nonneg (h*n)) (v:=‖sample h (line α d v) n‖)
    (fun i => (hg i).trans ((mul_le_mul_of_nonneg_left (line_mass ha hb hd hv i)
      (by positivity : 0 ≤ h/(2*π))).trans_eq (by ring)))).trans_eq ?_
  unfold price c₀
  rw [div_eq_mul_inv]
  ring

end GsqgSingular.PreparedYoung
