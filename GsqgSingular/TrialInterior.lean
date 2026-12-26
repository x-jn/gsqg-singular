/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialMoving
public import GsqgSingular.TrialPlateau
public import GsqgSingular.ScalesUniform
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Interior of the central cell

Every scaled comparison square of radius D times a fixed power of Q
stays strictly inside the physical cell, uniformly in row length.
-/

noncomputable section
open Set Real Filter
namespace GsqgSingular.TrialYoung
open Scales FrameChain MovingFrame

variable {α b s t : ℝ} {p : Stage b} {i : ℕ}

theorem inside_of_norm {x : Point} (hx : ‖x‖ ≤ 1) : x ∈ interior cell := by
  rw [Prod.norm_def, Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at hx
  have hπ : (1:ℝ) < π := by linarith [Real.pi_gt_three]
  rw [cell, ← Icc_prod_Icc, interior_prod_eq, interior_Icc]
  exact ⟨abs_lt.mp (hx.1.trans_lt hπ),abs_lt.mp (hx.2.trans_lt hπ)⟩

theorem square_inside (ht : t ∈ Icc 0 (T b)) (hδ : p.F.δ (w b i) t ≤ 2*w b i)
    (h : 4*w b i*s ≤ 1) {x : Point} (hx : ‖x‖ ≤ s) :
    p.F.A (w b i) t x ∈ interior cell := by
  apply inside_of_norm
  refine (PV.norm_le_radius _).trans ?_
  have hd := p.F.δ_pos (w_pos b i) ht
  change PV.radius (p.F.δ (w b i) t • rotation (p.F.e t) x) ≤ _
  rw [PV.Convolution.radius_smul,OldField.radius_rotation (p.F.unit t ht),abs_of_pos hd]
  have hw := w_pos b i
  exact (mul_le_mul hδ ((PV.Convolution.radius_le_twice x).trans
    (mul_le_mul_of_nonneg_left hx zero_le_two)) (PV.radius_nonneg _) (by positivity : 0 ≤ 2*w b i)).trans
      (by linarith only [h])

theorem box_inside_uniform (α : ℝ) (k : ℕ) :
    ∀ᶠ b : ℝ in atTop, ∀ i : ℕ,
      4*w b i*(exp (α/100 * √(L b i)) * Q b (i+1)^k) ≤ 1 := by
  filter_upwards [uniform_log_cost (p := 9/10) (q := 1/2) (ε := 1)
    (by norm_num) (by norm_num) (by norm_num) (log 4) 0 (k*(25/16)) (α/100)] with b hb
  intro i
  have hw := w_pos b i
  have hQ := Q_pos b (i+1)
  rw [← Real.log_le_log_iff (by positivity) zero_lt_one, Real.log_one,
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) hw.ne', Real.log_mul (exp_pos _).ne' (pow_pos hQ k).ne',
    log_w, Real.log_exp, Real.log_pow, log_Q, log_L_succ, Real.sqrt_eq_rpow]
  linarith only [hb i]

theorem moving_inside_uniform :
    ∀ᶠ b : ℝ in atTop, ∀ (p : Stage b) (i : ℕ) (t : ℝ), t ∈ Icc 0 (T b) →
      p.F.δ (w b i) t ≤ 2*w b i → Inside b p i t := by
  filter_upwards [eventually_gt_atTop 0,box_inside_uniform 0 1] with b hb he
  intro p i t ht hd x hx
  have hi : 4*w b i*Q b (i+1) ≤ 1 := by simpa using he i
  refine square_inside ht hd hi ?_
  obtain ⟨hx₁,hx₂⟩ := (rect_mem x).mp hx
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]
  exact ⟨hx₁,hx₂.trans ((inv_le_one_of_one_le₀
    (one_le_pow₀ (one_lt_L hb (i+1)).le)).trans (one_le_Q _ _))⟩

theorem radial_plateau {e : Point} {δ R : ℝ} {f : Field} (he : dot e e = 1)
    (hδ : 0 < δ) (hR : 1/2 ≤ R)
    (h : ∀ x : Point, |x.1| ≤ R → |x.2| ≤ 1/2 → f (TrialGap.axes e δ x) = 1) :
    ∀ x ∈ OldField.rectangle e (δ/2) (δ/2), f x = 1 := by
  have hm : δ/2 ≤ δ*R := by nlinarith
  intro x hx
  rw [plateau_pull he hδ (by linarith) h x (OldField.rectangle_mono hm le_rfl hx)]
  simpa only [map_zero] using h 0 (by simp; linarith) (by norm_num)

end GsqgSingular.TrialYoung
