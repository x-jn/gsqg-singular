/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszVertical
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-!
# Absolute convergence after one translation difference

The zero horizontal block is not in L¹ at infinity. Its difference
under translation is. We isolate the integrable unit-frequency
kernel and use the monotonicity of the bounded remainder.
-/

noncomputable section
open Set MeasureTheory Filter Real
open scoped Topology
namespace GsqgSingular.Riesz

variable {α q k M : ℝ} {f : ℝ → ℝ}

private theorem shift_interval (hf : Continuous f) (hm : ∀ x, ‖f x‖ ≤ M) (h a b : ℝ) :
    |∫ x in a..b, f (x-h) - f x| ≤ 2 * M * |h| := by
  have hj (t : ℝ) : |∫ x in t-h..t, f x| ≤ M * |h| := by
    simpa only [Real.norm_eq_abs,sub_sub_cancel] using
      intervalIntegral.norm_integral_le_of_norm_le_const
        (a:=t-h) (b:=t) (f:=f) (C:=M) (fun x _ => hm x)
  have hc : Continuous (fun x => f (x-h)) := hf.comp (continuous_id.sub continuous_const)
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_right f]
  have he : (∫ x in a-h..b-h, f x) - (∫ x in a..b, f x) =
      (∫ x in a-h..a, f x) - (∫ x in b-h..b, f x) := by
    have hh (x y z : ℝ) := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ:=volume) x y) (hf.intervalIntegrable y z)
    linarith only [hh (a-h) a b,hh (a-h) (b-h) b]
  rw [he]
  exact (abs_sub _ _).trans (by linarith only [hj a,hj b])

private theorem shift_sign (hf : Continuous f) (hm : ∀ x, ‖f x‖ ≤ M) {h a b : ℝ}
    (hab : a ≤ b)
    (hs : (∀ x ∈ Icc a b, f x ≤ f (x-h)) ∨ (∀ x ∈ Icc a b, f (x-h) ≤ f x)) :
    (∫ x in a..b, ‖f (x-h) - f x‖) ≤ 2 * M * |h| := by
  apply le_trans _ (shift_interval hf hm h a b)
  rcases hs with hs | hs
  · apply le_trans _ (le_abs_self _)
    apply le_of_eq
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab]
    exact fun x hx => Real.norm_of_nonneg (sub_nonneg.mpr (hs x hx))
  · apply le_trans _ (neg_le_abs _)
    rw [← intervalIntegral.integral_neg]
    apply le_of_eq
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab]
    exact fun x hx => Real.norm_of_nonpos (sub_nonpos.mpr (hs x hx))

/-- Single-crossing estimate for an even bounded decreasing function,
without assuming integrability of the original function. -/
theorem radial_shift (hf : Continuous f) (hm : ∀ x, ‖f x‖ ≤ M)
    (hd : ∀ x y : ℝ, x^2 ≤ y^2 → f y ≤ f x) (h : ℝ) :
    Integrable (fun x => f (x-h) - f x) ∧
    (∫ x, ‖f (x-h) - f x‖) ≤ 4 * M * |h| := by
  have hc : Continuous (fun x => f (x-h) - f x) := (hf.comp (continuous_id.sub continuous_const)).sub hf
  have hb : ∀ᶠ R : ℝ in atTop, (∫ x in -R..R, ‖f (x-h) - f x‖) ≤ 4 * M * |h| := by
    filter_upwards [eventually_ge_atTop |h|] with R hR
    have ha : -R ≤ h/2 := by linarith [abs_nonneg h,neg_le_abs h]
    have hb : h/2 ≤ R := by linarith [abs_nonneg h,le_abs_self h]
    have hs₁ : (∫ x in -R..h/2, ‖f (x-h) - f x‖) ≤ 2 * M * |h| := by
      apply shift_sign hf hm ha
      rcases le_total 0 h with hh | hh
      · right
        exact fun x hx => hd _ _ (by nlinarith only [mul_nonneg hh (sub_nonneg.mpr hx.2)])
      · left
        exact fun x hx => hd _ _ (by nlinarith only [mul_nonpos_of_nonpos_of_nonneg hh (sub_nonneg.mpr hx.2)])
    have hs₂ : (∫ x in h/2..R, ‖f (x-h) - f x‖) ≤ 2 * M * |h| := by
      apply shift_sign hf hm hb
      rcases le_total 0 h with hh | hh
      · left
        exact fun x hx => hd _ _ (by nlinarith only [mul_nonneg hh (sub_nonneg.mpr hx.1)])
      · right
        exact fun x hx => hd _ _ (by nlinarith only [mul_nonpos_of_nonpos_of_nonneg hh (sub_nonneg.mpr hx.1)])
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.norm.intervalIntegrable (-R) (h/2)) (hc.norm.intervalIntegrable _ R)]
    linarith only [hs₁,hs₂]
  have hi := integrable_of_intervalIntegral_norm_bounded _ (fun R => (hc.intervalIntegrable (-R) R).1)
    tendsto_neg_atTop_atBot tendsto_id hb
  exact ⟨hi,le_of_tendsto (intervalIntegral_tendsto_integral hi.norm tendsto_neg_atTop_atBot
    tendsto_id) hb⟩

/-- Real vertical kernel, including the convention of value zero on
the null diagonal. -/
def block (q k v : ℝ) : ℝ := Band.G q |k| |v|

theorem block_nonneg (hq : q ∈ Ioo (0:ℝ) 1) (k v : ℝ) : 0 ≤ block q k v := by
  by_cases hv : v = 0
  · simp [block,Band.G,hv]
  exact Band.G_nonneg hq _ (abs_pos.mpr hv)

theorem block_measurable (hq : q ∈ Ioo (0:ℝ) 1) (k : ℝ) : Measurable (block q k) := by
  have ha : Measurable (fun x : ℝ => |x|) := continuous_abs.measurable
  have hm := (Band.L_continuous hq |k|).measurable.comp ha
  have hs : MeasurableSet {x : ℝ | |x| = 0} := ha (measurableSet_singleton 0)
  unfold block Band.G Band.base
  exact Measurable.ite hs measurable_const
    ((Measurable.ite hs measurable_const
      (by fun_prop)).sub hm)

theorem block_integrable (hq : q ∈ Ioo (0:ℝ) 1) (hk : k ≠ 0) :
    Integrable (block q k) := by
  have h := vertical_integrable (α:=q+1) (by linarith only [hq.1]) (by linarith only [hq.2]) hk 0
  rw [add_sub_cancel_right] at h
  refine h.norm.congr (Eventually.of_forall fun v => ?_)
  change ‖wave 0 v * (block q k v:ℂ)‖ = _
  rw [norm_mul,wave_norm,one_mul,Complex.norm_real,Real.norm_of_nonneg (block_nonneg hq k _)]

theorem block_mass (hq : q ∈ Ioo (0:ℝ) 1) (hk : k ≠ 0) :
    (∫ v, block q k v) = (k^2)^(-((1-q)/2)) := by
  have h := vertical (α:=q+1) (by linarith only [hq.1]) (by linarith only [hq.2]) hk 0
  simpa [wave,block,integral_complex_ofReal,show -1+(q+1)/2 = -((1-q)/2) by ring] using h

/-- The difference used to enforce the mean-zero cancellation. -/
def diffBlock (q k h v : ℝ) : ℝ := block q k (v-h) - block q k v

private theorem block_split {v : ℝ} (hv : v ≠ 0) :
    block q 0 v = block q 1 v + Band.L q 1 |v| := by
  simp [block,Band.G,hv]

theorem diffBlock_integrable (hq : q ∈ Ioo (0:ℝ) 1) (h : ℝ) :
    Integrable (diffBlock q 0 h) ∧
    (∫ v, ‖diffBlock q 0 h v‖) ≤ 2 + 4 * Band.L q 1 0 * |h| := by
  let g := block q 1
  let f := fun x : ℝ => Band.L q 1 |x|
  have hc : Continuous f := (Band.L_continuous hq _).comp continuous_abs
  have hm (x) : ‖f x‖ ≤ Band.L q 1 0 := by
    rw [Real.norm_of_nonneg (Band.L_nonneg hq _ _)]
    exact Band.L_anti hq _ le_rfl (abs_nonneg x)
  have hd (x y : ℝ) (hxy : x^2 ≤ y^2) : f y ≤ f x :=
    Band.L_anti hq _ (abs_nonneg x) (sq_le_sq.mp hxy)
  obtain ⟨hf,hb⟩ := radial_shift hc hm hd h
  have hg : Integrable g := block_integrable hq one_ne_zero
  have hg' := hg.comp_sub_right h
  have hs : diffBlock q 0 h =ᵐ[volume] (fun x => (g (x-h) - g x) + (f (x-h) - f x)) := by
    filter_upwards [volume.ae_ne h, volume.ae_ne (0:ℝ)] with x hx hx'
    unfold diffBlock g f
    rw [block_split (sub_ne_zero.mpr hx),block_split hx']
    ring
  have hi := ((hg'.sub hg).add hf).congr hs.symm
  refine ⟨hi,?_⟩
  have hgi : (∫ x, ‖g x‖) = 1 := by
    simp only [g,Real.norm_of_nonneg (block_nonneg hq _ _)]
    rw [block_mass hq one_ne_zero,one_pow,one_rpow]
  have hgi' : (∫ x, ‖g (x-h)‖) = 1 := by
    rw [integral_sub_right_eq_self (fun x => ‖g x‖),hgi]
  apply le_trans (integral_mono_ae hi.norm ((hg'.norm.add hg.norm).add hf.norm) ?_)
  · change (∫ x, ‖g (x-h)‖ + ‖g x‖ + ‖f (x-h) - f x‖) ≤ _
    have hgf : Integrable (fun x => ‖g (x-h)‖ + ‖g x‖) := hg'.norm.add hg.norm
    rw [integral_add hgf hf.norm,integral_add hg'.norm hg.norm,hgi',hgi]
    linarith only [hb]
  · filter_upwards [hs] with x hx
    rw [hx]
    exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)

end GsqgSingular.Riesz
