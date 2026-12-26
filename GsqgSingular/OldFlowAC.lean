/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Stretch
public import GsqgSingular.PropagatorIVP

@[expose] public section

/-!
# Absolute continuity and comparison for the old support

All derivative inequalities in the path argument hold almost everywhere.
In particular the estimate will not require a time derivative of a
measurable matrix selection or a count of the pieces where it is continuous.
-/

noncomputable section
namespace GsqgSingular.OldFlow

open Set MeasureTheory Filter Real
open MovingFrame

variable {a b u t : ℝ}

def normE (x : Point) : ℝ := Stretch.length x.1 x.2

theorem normE_nonneg (x : Point) : 0 ≤ normE x := sqrt_nonneg _

theorem normE_sq (x : Point) : normE x ^ 2 = x.1 ^ 2 + x.2 ^ 2 :=
  sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem normE_fst (x : Point) : |x.1| ≤ normE x := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem normE_snd (x : Point) : |x.2| ≤ normE x := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

theorem normE_upper (x : Point) : normE x ≤ |x.1| + |x.2| := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  nlinarith only [sq_abs x.1, sq_abs x.2, mul_nonneg (abs_nonneg x.1) (abs_nonneg x.2)]

theorem norm_le_normE (x : Point) : ‖x‖ ≤ normE x :=
  max_le (normE_fst x) (normE_snd x)

theorem normE_le_norm (x : Point) : normE x ≤ 2 * ‖x‖ := by
  refine (normE_upper _).trans ?_
  rw [two_mul]
  exact add_le_add (norm_fst_le x) (norm_snd_le x)

theorem normE_smul (r : ℝ) (x : Point) : normE (r • x) = |r| * normE x := by
  simp only [normE,Stretch.length,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_pow,← mul_add]
  rw [sqrt_mul (sq_nonneg r),sqrt_sq_eq_abs]

theorem ac_pair {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {x : ℝ → E} {y : ℝ → F}
    (hx : AbsolutelyContinuousOnInterval x a b)
    (hy : AbsolutelyContinuousOnInterval y a b) :
    AbsolutelyContinuousOnInterval (fun r => (x r,y r)) a b := by
  apply squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ => _root_.dist_nonneg) (fun s => ?_)
    (by simpa using Tendsto.add hx hy)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => max_le
    (le_add_of_nonneg_right _root_.dist_nonneg) (le_add_of_nonneg_left _root_.dist_nonneg)

theorem ac_smooth {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {x : ℝ → E} {f : E → F}
    (hx : AbsolutelyContinuousOnInterval x a b)
    (hf : ∀ r ∈ uIcc a b, ContDiffAt ℝ 1 f (x r)) :
    AbsolutelyContinuousOnInterval (fun r => f (x r)) a b := by
  have hl : LocallyLipschitzOn (x '' uIcc a b) f := by
    rintro _ ⟨s,hs,rfl⟩
    obtain ⟨K,V,hV,hk⟩ := (hf s hs).exists_lipschitzOnWith
    exact ⟨K,V,mem_nhdsWithin_of_mem_nhds hV,hk⟩
  obtain ⟨K,hK⟩ := hl.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.image_of_continuousOn hx.continuousOn)
  exact hK.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hx

theorem ac_of_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x p : ℝ → E}
    (hab : a ≤ b) (hd : ∀ r ∈ Icc a b, HasDerivWithinAt x (p r) (Icc a b) r)
    (hp : ContinuousOn p (Icc a b)) : AbsolutelyContinuousOnInterval x a b := by
  rcases hab.eq_or_lt with rfl|hlt
  · exact .rfl
  have hu := uniqueDiffOn_Icc hlt
  apply ContDiffOn.absolutelyContinuousOnInterval
  rw [uIcc_of_le hlt.le]
  exact (contDiffOn_one_iff_derivWithin hu).mpr
    ⟨fun _ hr => (hd _ hr).differentiableWithinAt,
      hp.congr (fun r hr => (hd r hr).derivWithin (hu r hr))⟩

theorem ae_interior (a b : ℝ) : ∀ᵐ r : ℝ, r ∈ Icc a b → r ∈ Ioo a b := by
  apply (ae_restrict_iff' measurableSet_Icc).mp
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact ae_restrict_mem measurableSet_Ioo

theorem ac_sub {E : Type*} [NormedAddCommGroup E] {x : ℝ → E}
    (hx : AbsolutelyContinuousOnInterval x a b) (hu : u ∈ Icc a b)
    (ht : t ∈ Icc a b) : AbsolutelyContinuousOnInterval x u t :=
  hx.mono (uIcc_subset_uIcc (Icc_subset_uIcc hu) (Icc_subset_uIcc ht))

theorem ac_square {x : ℝ → ℝ} (hx : AbsolutelyContinuousOnInterval x a b) :
    AbsolutelyContinuousOnInterval (fun r => x r ^ 2) a b := by
  simp_rw [sq]
  exact hx.fun_mul hx

theorem ac_increment {x d : ℝ → ℝ} (hab : a ≤ b) (hx : AbsolutelyContinuousOnInterval x a b)
    (hd : IntervalIntegrable d volume a b)
    (h : ∀ᵐ r, r ∈ Icc a b → |deriv x r| ≤ d r) :
    |x b - x a| ≤ ∫ r in a..b, d r := by
  rw [← hx.integral_deriv_eq_sub,← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans
    (intervalIntegral.integral_mono_ae_restrict hab hx.intervalIntegrable_deriv.norm hd ?_)
  filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae h] with r hr h'
  exact h' hr

theorem ac_decrease {x : ℝ → ℝ} (hab : a ≤ b) (hx : AbsolutelyContinuousOnInterval x a b)
    (h : ∀ᵐ r, r ∈ Icc a b → deriv x r ≤ 0) : x b ≤ x a := by
  rw [← sub_nonpos,← hx.integral_deriv_eq_sub]
  have hc : IntervalIntegrable (fun _ => (0:ℝ)) volume a b := intervalIntegrable_const
  have he := intervalIntegral.integral_mono_ae_restrict hab hx.intervalIntegrable_deriv hc
    ((ae_restrict_iff' measurableSet_Icc).mpr h)
  simpa using he

/-- A quotient estimate that permits the numerator to vanish. -/
theorem ac_ratio {f g E : ℝ → ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : AbsolutelyContinuousOnInterval g a b)
    (hp : ∀ r ∈ Icc a b, 0 < g r) (hi : IntervalIntegrable E volume a b)
    (hd : ∀ᵐ r, r ∈ Icc a b → ∃ f' g', HasDerivAt f f' r ∧ HasDerivAt g g' r ∧
      f' * g r - f r * g' ≤ E r * f r * g r) :
    f b * g a ≤ f a * g b * Real.exp (∫ r in a..b, E r) := by
  let H t := ∫ r in a..t, E r
  have hH : AbsolutelyContinuousOnInterval H a b :=
    hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hen : AbsolutelyContinuousOnInterval (fun t => Real.exp (-H t)) a b :=
    ac_smooth (f := Real.exp) hH.neg (fun _ _ => Real.contDiff_exp.contDiffAt)
  have hgi : AbsolutelyContinuousOnInterval (fun t => (g t)⁻¹) a b :=
    ac_smooth (f := fun y : ℝ => y⁻¹) hg (fun r hr =>
      contDiffAt_id.inv (hp r (by rwa [uIcc_of_le hab] at hr)).ne')
  have hr : AbsolutelyContinuousOnInterval (fun t => f t / g t * Real.exp (-H t)) a b := by
    simp_rw [div_eq_mul_inv]
    exact (hf.fun_mul hgi).fun_mul hen
  have hm : f b / g b * Real.exp (-H b) ≤ f a / g a * Real.exp (-H a) := by
    apply ac_decrease hab hr
    filter_upwards [hd,hi.ae_hasDerivAt_integral] with r hd' hh h
    obtain ⟨f',g',df,dg,he⟩ := hd' h
    have hp' := hp r h
    have dh : HasDerivAt H (E r) r := hh (Icc_subset_uIcc h) a left_mem_uIcc
    have nh : HasDerivAt (fun y => -H y) (-E r) r := dh.neg
    rw [((df.fun_div dg hp'.ne').fun_mul nh.exp).deriv]
    have hle := mul_le_mul_of_nonneg_right he (Real.exp_pos (-H r)).le
    field_simp
    linarith only [hle]
  have ha := hp a (left_mem_Icc.mpr hab)
  have hb := hp b (right_mem_Icc.mpr hab)
  rw [show H a = 0 by simp [H],neg_zero,Real.exp_zero,mul_one,Real.exp_neg] at hm
  change _ ≤ _ * Real.exp (H b)
  have hb' := Real.exp_pos (H b)
  field_simp at hm
  linarith only [hm]

end GsqgSingular.OldFlow
end
