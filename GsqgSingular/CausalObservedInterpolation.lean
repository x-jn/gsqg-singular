/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedL2
public import GsqgSingular.CausalObservedRadial
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# A local interpolation step for the radial velocity

The paper's L² comparison also gives the derivative estimate used in
the radial lemma. This argument uses the second derivative of the
transported profile and only one derivative of the comparison field.
The observation has no derivative loss in the comparison error.
-/

noncomputable section

open Set MeasureTheory Metric
open scoped ContDiff
namespace GsqgSingular.Causal.Observed
open PV
variable {r δ R h A U : ℝ} {f q : Field}

theorem core_area (hr : 0 < r) :
    (∫ _ : Point in core r, (1:ℝ)) = Real.pi * r^2 := by
  have he := radial_area (fun _ => 1) (measurableSet_Iic (a := r))
  rw [Ioi_inter_Iic, ← intervalIntegral.integral_of_le hr.le] at he
  simp only [mul_one, integral_id] at he
  exact he.trans (by ring)

/-- A local L² estimate provides at least one good point within r
of the prescribed point. -/
theorem point_near (hr : 0 < r) (hh : 0 < h) (hf : Continuous f)
    (he : (∫ y in core R, f y^2) ≤ (r*h)^2) (x : Point) (hx : 2 * (‖x‖ + r) ≤ R) :
    ∃ y, ‖y - x‖ ≤ r ∧ |f y| ≤ h := by
  let g := (core R).indicator (fun y => f y^2)
  have hg : Integrable g :=
    ((hf.pow 2).continuousOn.integrableOn_compact (core_compact R)).integrable_indicator
      (core_measurable _)
  by_contra! hneg
  have hm (z : Point) : (core r).indicator (fun _ => h^2) z ≤ g (x+z) := by
    by_cases hz : z ∈ core r
    · have hz' : ‖z‖ ≤ r := (norm_le_radius _).trans hz
      have hR : x+z ∈ core R := (PV.Convolution.radius_le_twice _).trans
        (by linarith only [hx,norm_add_le x z,hz'])
      rw [indicator_of_mem hz, show g (x+z) = _ from indicator_of_mem hR (fun y => f y ^ 2)]
      have hlow := hneg (x+z) (by rwa [add_sub_cancel_left])
      exact sq_le_sq.mpr (by rw [abs_of_pos hh]; exact hlow.le)
    · rw [indicator_of_notMem hz]
      exact Set.indicator_nonneg (fun y _ => sq_nonneg (f y)) _
  have hin : Integrable ((core r).indicator (fun _ => h^2)) :=
    (integrableOn_const (core_compact r).measure_lt_top.ne).integrable_indicator (core_measurable r)
  let _ : Measure.IsAddHaarMeasure (volume : Measure Point) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  have hle := integral_mono hin (hg.comp_add_left x) hm
  rw [integral_indicator (core_measurable r), integral_add_left_eq_self] at hle
  unfold g at hle
  rw [integral_indicator (core_measurable R)] at hle
  have hv := core_area hr
  rw [setIntegral_const, smul_eq_mul, mul_one] at hv
  rw [setIntegral_const, smul_eq_mul,hv] at hle
  have hπ : 1 < Real.pi := by linarith only [Real.pi_gt_three]
  have hab := mul_lt_mul_of_pos_right hπ (show 0 < (r*h)^2 by positivity)
  linarith only [he, hle, hab]

theorem scaled_lipschitz (hδ : 0 < δ) (hf : Differentiable ℝ f)
    (hd : ∀ y, δ * ‖fderiv ℝ f y‖ ≤ A) (x y : Point) :
    |f y - f x| ≤ A/δ * ‖y-x‖ := by
  rw [← Real.norm_eq_abs]
  exact (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf z) (fun z _ => (le_div_iff₀' hδ).mpr (hd z)) (mem_univ x) (mem_univ y)

theorem interpolation_zero (hδ : 0 < δ) (hh : 0 < h) (hh' : h ≤ 1) (hA : 1 ≤ A)
    (hU : U * h = 1) (hR : 6 * U ≤ R)
    (hq : Differentiable ℝ q) (hf : Differentiable ℝ f)
    (hq' : ∀ y, δ * ‖fderiv ℝ q y‖ ≤ U) (hf' : ∀ y, δ * ‖fderiv ℝ f y‖ ≤ A)
    (he : (∫ y in core (R * δ), (q y - f y)^2) ≤ (δ * h^3)^2)
    (x : Point) (hx : ‖x‖ ≤ U * δ + δ) : |q x - f x| ≤ (A + 2) * h := by
  have hu : 0 < U := (mul_pos_iff_of_pos_right hh).mp (by rw [hU]; exact zero_lt_one)
  have hu' : 1 ≤ U := by linarith only [hU,mul_le_of_le_one_right hu.le hh']
  have ha := zero_lt_one.trans_le hA
  have hh₂ := pow_le_one₀ hh.le hh' (n := 2)
  have hlocal : 2 * (‖x‖ + δ*h^2) ≤ R * δ := by
    linarith only [hx, mul_le_mul_of_nonneg_right hR hδ.le,
      mul_le_of_le_one_right hδ.le hh₂, le_mul_of_one_le_left hδ.le hu']
  obtain ⟨y,hy,hgood⟩ := point_near (r := δ * h^2) (by positivity) hh
    (f := fun z => q z - f z) (hq.continuous.sub hf.continuous)
    (he.trans_eq (by ring)) x hlocal
  have huq := (scaled_lipschitz hδ hq hq' x y).trans
    (mul_le_mul_of_nonneg_left hy (div_nonneg hu.le hδ.le))
  have huf := (scaled_lipschitz hδ hf hf' x y).trans
    (mul_le_mul_of_nonneg_left hy (div_nonneg ha.le hδ.le))
  rw [show U/δ * (δ*h^2) = h by
    calc
      _ = (U*h)*h := by field_simp
      _ = h := by rw [hU,one_mul]] at huq
  rw [show A/δ * (δ*h^2) = A*h^2 by field_simp] at huf
  have hff := huf.trans (mul_le_mul_of_nonneg_left (by nlinarith only [hh,hh'] : h^2 ≤ h) ha.le)
  obtain ⟨hq₁,hq₂⟩ := abs_le.mp huq
  obtain ⟨hf₁,hf₂⟩ := abs_le.mp hff
  obtain ⟨he₁,he₂⟩ := abs_le.mp hgood
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem scaled_remainder (hδ : 0 < δ) (hh : 0 < h) (hU : U*h = 1)
    (hq : ContDiff ℝ ∞ q) (hqq : ∀ y, δ^2 * ‖fderiv ℝ (fderiv ℝ q) y‖ ≤ U)
    (x y : Point) (hy : ‖y-x‖ = δ*h) :
    |q y - q x - fderiv ℝ q x (y-x)| ≤ h := by
  have hpos : 0 < U := (mul_pos_iff_of_pos_right hh).mp (by rw [hU]; exact zero_lt_one)
  have hdiff := (hq.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hb (z : Point) (hz : z ∈ closedBall x (δ*h)) :
      ‖fderiv ℝ q z - fderiv ℝ q x‖ ≤ U/δ^2 * (δ*h) := by
    rw [mem_closedBall,dist_eq_norm] at hz
    exact ((convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => hdiff w) (fun w _ => (le_div_iff₀' (sq_pos_of_pos hδ)).mpr (hqq w))
      (mem_univ x) (mem_univ z)).trans (mul_le_mul_of_nonneg_left hz (by positivity))
  rw [← Real.norm_eq_abs]
  have hy' : y ∈ closedBall x (δ*h) := by rw [mem_closedBall,dist_eq_norm,hy]
  refine ((convex_closedBall x (δ*h)).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hq.differentiable (by simp) z) hb (mem_closedBall_self (by positivity)) hy').trans_eq ?_
  rw [hy]
  calc
    _ = (U*h)*h := by field_simp
    _ = h := by rw [hU,one_mul]

theorem interpolation_one (hδ : 0 < δ) (hh : 0 < h) (hh' : h ≤ 1) (hA : 1 ≤ A)
    (hU : U * h = 1) (hR : 6 * U ≤ R)
    (hq : ContDiff ℝ ∞ q) (hf : Differentiable ℝ f)
    (hq' : ∀ y, δ * ‖fderiv ℝ q y‖ ≤ U) (hf' : ∀ y, δ * ‖fderiv ℝ f y‖ ≤ A)
    (hqq : ∀ y, δ^2 * ‖fderiv ℝ (fderiv ℝ q) y‖ ≤ U)
    (he : (∫ y in core (R * δ), (q y - f y)^2) ≤ (δ * h^3)^2)
    (x : Point) (hx : radius x ≤ U * δ) :
    δ * ‖fderiv ℝ q x‖ ≤ 3 * A + 5 := by
  have hA' := zero_lt_one.trans_le hA
  have hx' := (norm_le_radius x).trans hx
  have h0 := interpolation_zero hδ hh hh' hA hU hR (hq.differentiable (by simp)) hf hq' hf' he
  rw [← le_div_iff₀' hδ]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let y := x + (δ*h) • v
  have hy : ‖y-x‖ = δ*h := by
    rw [show y - x = (δ*h) • v from add_sub_cancel_left _ _, norm_smul, hv, mul_one,
      Real.norm_of_nonneg (mul_pos hδ hh).le]
  have hy' : ‖y‖ ≤ U*δ + δ := by
    linarith only [hx',hy,norm_sub_norm_le y x,mul_le_of_le_one_right hδ.le hh']
  have hp := abs_le.mp (h0 x (hx'.trans (le_add_of_nonneg_right hδ.le)))
  have hp' := abs_le.mp (h0 y hy')
  have hf₁ := scaled_lipschitz hδ hf hf' x y
  rw [hy,show A/δ * (δ*h) = A*h by field_simp] at hf₁
  have hrem := scaled_remainder hδ hh hU hq hqq x y hy
  rw [show y - x = (δ*h) • v from add_sub_cancel_left _ _,map_smul,smul_eq_mul] at hrem
  have hle : |δ*h * fderiv ℝ q x v| ≤ (3*A+5)*h := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hf₁
    obtain ⟨h₃,h₄⟩ := abs_le.mp hrem
    exact abs_le.mpr ⟨by linarith [hp.2,hp'.1],by linarith [hp.1,hp'.2]⟩
  rw [abs_mul,abs_of_pos (mul_pos hδ hh),mul_right_comm] at hle
  rw [Real.norm_eq_abs]
  exact (le_div_iff₀' hδ).mpr ((mul_le_mul_iff_left₀ hh).mp hle)

end GsqgSingular.Causal.Observed
