/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PeriodicYoungTube
public import GsqgSingular.RieszPeriod

@[expose] public section

/-!
# Horizontal contour shift on the full physical lattice

The two short sides cancel pointwise by the seam identity. The shift
depends only on the sign of the integer harmonic. The zero mode is
included.
-/

noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology Interval
namespace GsqgSingular.PeriodicYoung

variable {α δ s t : ℝ} {Y : ℂ}

private theorem height_le (hδ : 0 < δ) (ht : |t| ≤ δ/8) :
    [[(0:ℝ),t]] ⊆ Icc (-(δ/8)) (δ/8) :=
  uIcc_subset_Icc (abs_le.mp (by rw [abs_zero]; positivity)) (abs_le.mp ht)

theorem contour (hδ : 0 < δ) (ht : |t| ≤ δ/8) {F : ℂ → ℂ}
    (hd : DifferentiableOn ℂ F (strip δ))
    (hp : ∀ u : ℝ, |u| ≤ δ/8 →
      F ((π:ℂ)+(u:ℂ)*Complex.I) = F ((-π:ℝ)+(u:ℂ)*Complex.I)) :
    (∫ x : ℝ in Icc (-π) π, F (x:ℂ)) =
      ∫ x : ℝ in Icc (-π) π, F ((x:ℂ)+(t:ℂ)*Complex.I) := by
  let a := ((-π:ℝ):ℂ)
  let b := (π:ℂ)+(t:ℂ)*Complex.I
  have h₁ : a.re = -π := by simp [a]
  have h₂ : b.re = π := by simp [b]
  have h₃ : a.im = 0 := by simp [a]
  have h₄ : b.im = t := by simp [b]
  have hs : ∀ w : ℂ, w.re ∈ [[a.re,b.re]] → w.im ∈ [[a.im,b.im]] → w ∈ strip δ := by
    intro w hx hy
    rw [h₁,h₂,uIcc_of_le (by linarith [pi_pos])] at hx
    rw [h₃,h₄] at hy
    exact ⟨(abs_le.mpr hx).trans_lt pi_lt_four,
      (abs_le.mpr (height_le hδ ht hy)).trans_lt (by linarith)⟩
  have hr := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F a b
    (hd.mono (fun w hw => hs w hw.1 hw.2))
  have he : (∫ u : ℝ in (0:ℝ)..t, F ((π:ℂ)+(u:ℂ)*Complex.I)) =
      ∫ u : ℝ in (0:ℝ)..t, F ((-π:ℝ)+(u:ℂ)*Complex.I) :=
    intervalIntegral.integral_congr fun u hu => hp u (abs_le.mpr (height_le hδ ht hu))
  rw [h₁,h₂,h₃,h₄,he,add_sub_cancel_right] at hr
  simp only [Complex.ofReal_zero,zero_mul,add_zero] at hr
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [pi_pos]),
    ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
  exact sub_eq_zero.mp hr

def osc (n : ℤ) (w : ℂ) := Complex.exp (-Complex.I * n * w)

theorem osc_seam (n : ℤ) (t : ℝ) :
    osc n ((π:ℂ)+(t:ℂ)*Complex.I) = osc n ((-π:ℝ)+(t:ℂ)*Complex.I) := by
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨-n,?_⟩
  push_cast
  ring

theorem osc_norm (n : ℤ) (x t : ℝ) :
    ‖osc n ((x:ℂ)+(t:ℂ)*Complex.I)‖ = exp ((n:ℝ)*t) := by
  rw [osc,Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

theorem osc_real (n : ℤ) (x : ℝ) : osc n x = Riesz.wave n x := by
  simp [osc,Riesz.wave]

def slide (δ : ℝ) (n : ℤ) := if (n:ℝ) < 0 then δ/8 else -(δ/8)

theorem slide_le (hδ : 0 < δ) (n : ℤ) : |slide δ n| ≤ δ/8 := by
  unfold slide
  split <;> simp [abs_of_pos hδ,abs_div]

theorem slide_mul (δ : ℝ) (n : ℤ) : (n:ℝ)*slide δ n = -(δ*|(n:ℝ)|)/8 := by
  unfold slide
  split
  · next h => rw [abs_of_neg h]; ring
  · next h => rw [abs_of_nonneg (not_lt.mp h)]; ring

def traceMode (α δ : ℝ) (n : ℤ) (s : ℝ) (Y : ℂ) (w : ℂ) :=
  osc n w * Riesz.complexGreen α w (δ*Y-s)

def lineKernel (α δ : ℝ) (n : ℤ) (s : ℝ) (Y : ℂ) :=
  (2*π)⁻¹ • ∫ x : ℝ in Icc (-π) π, traceMode α δ n s Y x

theorem trace_holomorphic (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (n : ℤ) (hs : |s| ≤ δ/8) (hy : Y ∈ domain) :
    DifferentiableOn ℂ (traceMode α δ n s Y) (strip δ) :=
  (show DifferentiableOn ℂ (osc n) (strip δ) by unfold osc; fun_prop).mul
    (Riesz.complexGreen_holomorphic ha hb hδ (strip_open _) differentiableOn_id
      (differentiableOn_const _) (fun _ hw => separated hδ hd hs hw hy))

theorem trace_seam (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (n : ℤ) (hs : |s| ≤ δ/8) (hy : Y ∈ domain) (ht : |t| ≤ δ/8) :
    traceMode α δ n s Y ((π:ℂ)+(t:ℂ)*Complex.I) =
      traceMode α δ n s Y ((-π:ℝ)+(t:ℂ)*Complex.I) := by
  have ht' := (separated hδ hd hs (strip_real hδ (s:=0) (by simp [pi_pos.le])) hy).right
  rw [traceMode,traceMode,osc_seam,Riesz.complexGreen_seam ha hb (by linarith : |t| ≤ 1/2) ht']

theorem lineKernel_bound (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (n : ℤ) (hs : |s| ≤ δ/8) (hy : Y ∈ domain) :
    ‖lineKernel α δ n s Y‖ ≤
      exp (-(δ*|(n:ℝ)|)/8) * (Riesz.complexConstant α * δ^(-α)) := by
  let t := slide δ n
  have ht := slide_le hδ n
  have he := contour hδ ht (trace_holomorphic ha hb hδ hd n hs hy)
    (fun _ hu => trace_seam ha hb hδ hd n hs hy hu)
  let B := exp (-(δ*|(n:ℝ)|)/8) * (Riesz.complexConstant α * δ^(-α))
  have hx : ∀ᵐ x : ℝ ∂volume.restrict (Icc (-π:ℝ) π),
      ‖traceMode α δ n s Y ((x:ℂ)+(t:ℂ)*Complex.I)‖ ≤ B := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [traceMode,norm_mul,osc_norm,show (n:ℝ)*t = -(δ*|(n:ℝ)|)/8 from slide_mul _ _]
    exact mul_le_mul_of_nonneg_left (Riesz.complexGreen_bound ha hb hδ hd
      (separated hδ hd hs (strip_shift hδ (abs_le.mpr hx) ht) hy)) (exp_pos _).le
  rw [lineKernel,he,norm_smul,Real.norm_of_nonneg (inv_pos.mpr two_pi_pos).le,
    inv_mul_le_iff₀ two_pi_pos]
  refine (norm_integral_le_of_norm_le_const hx).trans_eq ?_
  rw [Measure.real,Measure.restrict_apply_univ,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith [pi_pos]),
    show π - -π = 2*π by ring,mul_comm B]

end GsqgSingular.PeriodicYoung
