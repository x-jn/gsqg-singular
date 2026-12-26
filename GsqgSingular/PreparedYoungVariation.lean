/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungLattice
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# Variation with respect to the source, mesh and clock

The displacement of the physical frequency costs one power of the
integer harmonic at fixed scales. This estimate will be used on each
individual mode before summing with a common Gevrey majorant.
-/

noncomputable section
open Set Real Filter MeasureTheory
open scoped Topology

namespace GsqgSingular.PreparedYoung
open PeriodicYoung (domain target target_subset domain_open)
open PreparedOld (transform)
open Horizontal.Capped (Grid)

variable {α d R h h' a a' b b' M ε : ℝ} {Y : ℂ} {f g : Field}

theorem osc_dist (ξ η x : ℝ) : ‖osc ξ x - osc η x‖ ≤ |ξ-η| * |x| := by
  have he : osc ξ x - osc η x =
      osc η x * (Complex.exp (Complex.I * ((↑((η-ξ)*x)):ℂ)) - 1) := by
    rw [mul_sub,mul_one,osc,osc,← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [he,norm_mul,osc_norm,one_mul]
  simpa only [Real.norm_eq_abs,abs_mul,abs_sub_comm η ξ] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=(η-ξ)*x))

def slice (α d h : ℝ) (f : Field) (n : ℤ) (Y : ℂ) :=
  transform (stream α d f Y) (h*n)

theorem slice_eq (α d h : ℝ) (f : Field) (n : ℤ) (Y : ℂ) :
    slice α d h f n Y = ∫ x, osc (h*n) x * stream α d f Y x := rfl

theorem slice_bound (ha : 1 < α) (hb : α < 2) (d h : ℝ)
    (hi : Integrable f) (n : ℤ) (hy : Y ∈ domain) :
    ‖slice α d h f n Y‖ ≤ size f * massBound α :=
  (PreparedOld.norm_transform_le _ _).trans (stream_mass ha hb d hi hy)

theorem slice_data (ha : 1 < α) (hb : α < 2) (d h : ℝ)
    (hi : Integrable f) (hj : Integrable g) (n : ℤ) (hy : Y ∈ domain) :
    ‖slice α d h f n Y - slice α d h g n Y‖ ≤ size (f-g) * massBound α := by
  have hu := slice_bound ha hb d h (hi.sub hj) n hy
  rw [slice_eq,slice_eq,← integral_sub
    (osc_integrable (stream_integrable ha hb d hi hy) (h*n))
    (osc_integrable (stream_integrable ha hb d hj hy) (h*n))]
  rw [slice_eq,stream_sub ha hb d hi hj hy] at hu
  simpa only [Pi.sub_apply,mul_sub] using hu

theorem slice_freq (ha : 1 < α) (hb : α < 2) (hd : 0 < d) (hR : 0 ≤ R)
    (hi : Integrable f) (hc : confined R f) (h h' : ℝ) (n : ℤ) (hy : Y ∈ domain) :
    ‖slice α d h f n Y - slice α d h' f n Y‖ ≤
      |h-h'| * |(n:ℝ)| * (d+R) * (size f * massBound α) := by
  have hj := stream_integrable ha hb d hi hy
  rw [slice_eq,slice_eq,← integral_sub (osc_integrable hj (h*n)) (osc_integrable hj (h'*n))]
  refine (norm_integral_le_of_norm_le
    (hj.norm.const_mul (|h-h'| * |(n:ℝ)| * (d+R))) ?_).trans ?_
  · filter_upwards with x
    rw [← sub_mul,norm_mul]
    rcases le_total (d+R) |x| with hx|hx
    · simp [stream_zero α hd hc Y hx]
    refine mul_le_mul_of_nonneg_right ((osc_dist _ _ _).trans ?_) (norm_nonneg _)
    rw [← sub_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (stream_mass ha hb d hi hy) (by positivity)

def amplitude (h b : ℝ) := b * (h/(2*π))

theorem amplitude_bound (hh : 0 ≤ h) (hb : 0 ≤ b) (hu : h ≤ M) (hv : b ≤ M) :
    |amplitude h b| ≤ M^2 := by
  rw [amplitude,abs_of_nonneg (by positivity),sq]
  exact mul_le_mul hv ((div_le_self hh (by linarith [pi_gt_three])).trans hu)
    (by positivity) (hb.trans hv)

theorem amplitude_dist (hh : 0 ≤ h) (hb : 0 ≤ b') (hu : h ≤ M) (hv : b' ≤ M)
    (h₁ : |h-h'| ≤ ε) (h₂ : |b-b'| ≤ ε) :
    |amplitude h b - amplitude h' b'| ≤ 2*M*ε := by
  have he : 0 ≤ ε := (abs_nonneg _).trans h₁
  have hM := hh.trans hu
  have ht : amplitude h b - amplitude h' b' = ((b-b')*h + b'*(h-h'))/(2*π) := by
    unfold amplitude
    ring
  rw [ht,abs_div,abs_of_pos two_pi_pos]
  refine (div_le_self (abs_nonneg _) (by linarith [pi_gt_three])).trans ((abs_add_le _ _).trans ?_)
  rw [abs_mul,abs_mul,abs_of_nonneg hh,abs_of_nonneg hb]
  linarith only [mul_le_mul h₂ hu hh he,mul_le_mul hv h₁ (abs_nonneg _) hM]

def coeff (α d h b : ℝ) (f : Field) (n : ℤ) (Y : ℂ) :=
  (b:ℂ) * mode α d h f n Y

theorem coeff_eq (α d h b : ℝ) (f : Field) (n : ℤ) (Y : ℂ) :
    coeff α d h b f n Y = (amplitude h b:ℂ) * slice α d h f n Y := by
  rw [coeff,mode,PreparedOld.sample,amplitude,Complex.ofReal_mul,mul_assoc]
  rfl

theorem coeff_holomorphic (ha : 1 < α) (hb : α < 2) (d h b : ℝ)
    (hi : Integrable f) (n : ℤ) :
    DifferentiableOn ℂ (coeff α d h b f n) domain :=
  (mode_holomorphic ha hb d h hi n).const_mul _

def variation (α d R M : ℝ) (n : ℤ) :=
  M^2 * (massBound α + |(n:ℝ)| * (d+R)*(M*massBound α)) +
    2*M*(M*massBound α)

theorem variation_nonneg (ha : 1 < α) (hb : α < 2) (hd : 0 < d) (hR : 0 ≤ R)
    (hM : 0 ≤ M) (n : ℤ) : 0 ≤ variation α d R M n := by
  have := massBound_pos ha hb
  unfold variation
  positivity

theorem coeff_dist (ha : 1 < α) (hb : α < 2) (hd : 0 < d) (hR : 0 ≤ R)
    (hi : Integrable f) (hj : Integrable g) (hc : confined R g)
    (hh : h ∈ Icc 0 M) (h₁ : b ∈ Icc 0 M) (h₂ : b' ∈ Icc 0 M) (hg : size g ≤ M)
    (h₃ : size (f-g) ≤ ε) (h₄ : |h-h'| ≤ ε) (h₅ : |b-b'| ≤ ε)
    (n : ℤ) (hy : Y ∈ domain) :
    ‖coeff α d h b f n Y - coeff α d h' b' g n Y‖ ≤ ε * variation α d R M n := by
  have he := (size_nonneg _).trans h₃
  have hM := (size_nonneg _).trans hg
  have hm := massBound_pos ha hb
  have hr : size g * massBound α ≤ M * massBound α :=
    mul_le_mul_of_nonneg_right hg hm.le
  have hu : ‖slice α d h f n Y - slice α d h' g n Y‖ ≤
      ε*massBound α + ε* |(n:ℝ)| * (d+R)*(M*massBound α) := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (slice α d h g n Y) _).trans
      (add_le_add ((slice_data ha hb d h hi hj n hy).trans
        (mul_le_mul_of_nonneg_right h₃ hm.le)) ?_)
    apply (slice_freq ha hb hd hR hj hc h h' n hy).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₄ (abs_nonneg _)) (by positivity)) hr
        (mul_nonneg (size_nonneg _) hm.le) (by positivity)
  rw [coeff_eq,coeff_eq,show
    (amplitude h b:ℂ) * slice α d h f n Y - (amplitude h' b':ℂ) * slice α d h' g n Y =
      (amplitude h b:ℂ) * (slice α d h f n Y - slice α d h' g n Y) +
        ((amplitude h b:ℂ) - (amplitude h' b':ℂ))*slice α d h' g n Y by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs]
  exact (add_le_add
    (mul_le_mul (amplitude_bound hh.1 h₁.1 hh.2 h₁.2) hu (norm_nonneg _) (sq_nonneg _))
    (mul_le_mul (amplitude_dist hh.1 h₂.1 hh.2 h₂.2 h₄ h₅)
      ((slice_bound ha hb d h' hj n hy).trans hr) (norm_nonneg _) (by positivity))).trans_eq
    (by unfold variation; ring)

theorem coeff_deriv (α d h b : ℝ) (f : Field) (n : ℤ) (i : ℕ) (Y : ℂ) :
    iteratedDeriv i (coeff α d h b f n) Y =
      (b:ℂ) * iteratedDeriv i (mode α d h f n) Y := by
  unfold coeff
  rw [iteratedDeriv_const_mul_field]

theorem tube_difference {F H : ℂ → ℂ} (hF : DifferentiableOn ℂ F domain)
    (hH : DifferentiableOn ℂ H domain)
    (hM : ∀ Z ∈ domain, ‖F Z - H Z‖ ≤ M) (i : ℕ) (hy : Y ∈ target) :
    ‖iteratedDeriv i F Y - iteratedDeriv i H Y‖ ≤ M * jet i := by
  have hx := domain_open.mem_nhds (target_subset hy)
  rw [← iteratedDeriv_sub (hF.analyticAt hx).contDiffAt (hH.analyticAt hx).contDiffAt]
  exact tube_deriv (hF.sub hH) hM i hy

end GsqgSingular.PreparedYoung
