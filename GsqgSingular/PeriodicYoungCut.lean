/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszSmooth
public import GsqgSingular.Quotient
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-!
# A smooth periodic window for the first exterior stream

The smooth input cutoff is harmless on the support of the young source.
The periodic output cutoff is constant one in a neighborhood of the two
active bands, and vanishes outside 7δ/10 ≤ |y| ≤ 13δ/10 in the central cell.
No differentiability of the source is used.
-/

noncomputable section
open Set Real Filter
open scoped ContDiff Topology
namespace GsqgSingular.PeriodicYoung

variable {δ u v : ℝ}

def ramp (a b t : ℝ) := smoothTransition ((t-a)/(b-a))

theorem ramp_smooth (a b : ℝ) : ContDiff ℝ ∞ (ramp a b) :=
  smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem ramp_zero {a b x : ℝ} (hab : a < b) (hx : x ≤ a) : ramp a b x = 0 :=
  smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr hab.le))

theorem ramp_one {a b x : ℝ} (hab : a < b) (hx : b ≤ x) : ramp a b x = 1 :=
  smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr hab)).mpr (sub_le_sub_right hx _))

def shield (δ y : ℝ) := ramp (-(δ/4)^2) (-(δ/8)^2) (-y^2)

def window (δ y : ℝ) :=
  ramp (-cos (7*δ/10)) (-cos (18*δ/25)) (-cos y) *
  ramp (cos (13*δ/10)) (cos (32*δ/25)) (cos y)

theorem shield_smooth (δ : ℝ) : ContDiff ℝ ∞ (shield δ) :=
  (ramp_smooth _ _).comp (contDiff_id.pow 2).neg

theorem window_smooth (δ : ℝ) : ContDiff ℝ ∞ (window δ) :=
  ((ramp_smooth _ _).comp contDiff_cos.neg).mul ((ramp_smooth _ _).comp contDiff_cos)

theorem window_periodic (δ y : ℝ) (n : ℤ) : window δ (y+2*π*n) = window δ y := by
  rw [window,window,mul_comm (2*π) (n:ℝ),cos_add_int_mul_two_pi]

theorem shield_zero (hδ : 0 < δ) (hu : δ/4 ≤ |u|) : shield δ u = 0 := by
  apply ramp_zero
  · nlinarith [sq_pos_of_pos hδ]
  · nlinarith [sq_abs u]

theorem shield_one (hδ : 0 < δ) (hu : |u| ≤ δ/8) : shield δ u = 1 := by
  apply ramp_one
  · nlinarith [sq_pos_of_pos hδ]
  · nlinarith [sq_abs u,abs_nonneg u]

private theorem rising (hδ : 0 < δ) (hd : δ ≤ 1) :
    -cos (7*δ/10) < -cos (18*δ/25) :=
  neg_lt_neg (cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith [two_le_pi]) (by linarith))

private theorem falling (hδ : 0 < δ) (hd : δ ≤ 1) :
    cos (13*δ/10) < cos (32*δ/25) :=
  cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith [two_le_pi]) (by linarith)

theorem window_one (hδ : 0 < δ) (hd : δ ≤ 1)
    (hu : 18*δ/25 ≤ |u|) (hv : |u| ≤ 32*δ/25) : window δ u = 1 := by
  have h₁ := cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [two_le_pi]) hu
  have h₂ := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [two_le_pi]) hv
  rw [cos_abs] at h₁ h₂
  rw [window,ramp_one (rising hδ hd) (neg_le_neg h₁),ramp_one (falling hδ hd) h₂,one_mul]

theorem window_zero (hδ : 0 < δ) (hd : δ ≤ 1)
    (hu : |u| ≤ π) (hv : |u| ≤ 7*δ/10 ∨ 13*δ/10 ≤ |u|) : window δ u = 0 := by
  rcases hv with hv | hv
  · have h := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [two_le_pi]) hv
    rw [cos_abs] at h
    rw [window,ramp_zero (rising hδ hd) (neg_le_neg h),zero_mul]
  · have h := cos_le_cos_of_nonneg_of_le_pi (by linarith) hu hv
    rw [cos_abs] at h
    rw [window,ramp_zero (falling hδ hd) h,mul_zero]

theorem window_zero_nhds (hδ : 0 < δ) (hd : δ ≤ 1)
    (hu : |u| ≤ π) (hv : |u| < 7*δ/10 ∨ 13*δ/10 < |u|) :
    window δ =ᶠ[𝓝 u] fun _ => 0 := by
  rcases hv with hv | hv
  · have h := cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [two_le_pi]) hv
    rw [cos_abs] at h
    filter_upwards [continuous_cos.continuousAt.eventually (lt_mem_nhds h)] with v hh
    rw [window,ramp_zero (rising hδ hd) (neg_le_neg (le_of_lt hh)),zero_mul]
  · have h := cos_lt_cos_of_nonneg_of_le_pi (by linarith) hu hv
    rw [cos_abs] at h
    filter_upwards [continuous_cos.continuousAt.eventually (gt_mem_nhds h)] with v hh
    rw [window,ramp_zero (falling hδ hd) (le_of_lt hh),mul_zero]

end GsqgSingular.PeriodicYoung
