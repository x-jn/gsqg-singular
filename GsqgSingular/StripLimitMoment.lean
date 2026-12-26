/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.StripLimitMaximum

@[expose] public section

/-!
# Exact velocity derivative at a smooth maximum

Removing the moving cutoff under the integral is legitimate because
the scalar deficit is nonnegative and integrable against the homogeneous
weight. This proves an ordinary absolutely convergent integral formula
for the full derivative, including its symmetric part.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
namespace GsqgSingular.StripLimit.MaxKernel
open PV PV.Convolution GlobalEnergy Synthesis Terminal

variable {α : ℝ} {f : Field} {u : Point → Point}

def moment (α : ℝ) (f : Field) (i : Bool) (v y : Point) : ℝ :=
  (f y - f 0) * fderiv ℝ (physicalKernel α i) (-y) v

private theorem integrand_bound {B : ℝ} (hm : ∀ x, f x ≤ f 0)
    {k : Field} (h : ∀ z, 0 < radius z → ‖fderiv ℝ k z‖ ≤ B * radius z ^ (-2-α))
    (v y : Point) :
    ‖(f y - f 0) * fderiv ℝ k (-y) v‖ ≤ (B * ‖v‖) * deficit α f y := by
  by_cases hy : y = 0
  · simp [hy,deficit]
  have h₁ := h (-y) (by rw [radius_neg]; exact Terminal.radius_pos hy)
  rw [radius_neg] at h₁
  have h₂ := ((fderiv ℝ k (-y)).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right h₁ (norm_nonneg v))
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (hm y)),neg_sub,deficit]
  refine (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr (hm y))).trans_eq ?_
  ring

private theorem direction_limit (ha : 1 < α) (hu : α < 2) (hf : SmoothPeriodic f)
    (i : Bool) (v : Point) :
    Tendsto (fun d => fderiv ℝ (fun y => component i (exteriorVelocity α d identity f y)) 0 v)
      (𝓝[>] (0:ℝ)) (𝓝 (fderiv ℝ (fun y => component i (velocity α f y)) 0 v)) := by
  have h (w : Point → Point) : fderiv ℝ (fun y => component i (w y)) 0 v =
      v.1 * entry w i false + v.2 * entry w i true := EnergyUnique.gradient_components _ v
  simp_rw [h]
  exact ((entry_limit ha hu hf i false).const_mul v.1).add
    ((entry_limit ha hu hf i true).const_mul v.2)

theorem moment_formula (ha : 1 < α) (hu : α < 2) (hf : SmoothPeriodic f)
    (hm : ∀ x, f x ≤ f 0) (hc : Continuous u) (hp : Periodic u) (hl : VelocityLaw α f u)
    (i : Bool) (v : Point) :
    Integrable (moment α f i v) ∧
      fderiv ℝ (fun y => component i (u y)) 0 v = ∫ y, moment α f i v y := by
  let g : Field := fun y => f y - f 0
  have hg : SmoothPeriodic g :=
    sub_reg hf (g := fun _ => f 0) ⟨contDiff_const,fun _ _ => rfl⟩
  obtain ⟨A,hA⟩ := periodic_bounded hg
  have he : u = velocity α g := FourierUnique.velocity_unique hc
    (velocity_smooth hu.le hg).continuous hp (velocity_periodic _ _)
    (Shift.velocity_sub_const hf.1.continuous hl (f 0)) (velocity_law hu.le hg)
  let d := fun n : ℕ => 1 / ((n:ℝ) + 1)
  let k := fun n => correction α 1 (d n) identity i
  let F := fun n (y : Point) => g y * fderiv ℝ (k n) (-y) v
  have hpos (n) : 0 < d n := by unfold d; positivity
  have hs : Tendsto d atTop (𝓝[>] (0:ℝ)) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall hpos⟩
  have hmeas (n : ℕ) : AEStronglyMeasurable (F n) volume := by
    have hh := (correction_smooth α 1 (hpos n) identity_radius i).continuous_fderiv (by simp)
    exact (hg.1.continuous.mul ((hh.comp continuous_neg).clm_apply continuous_const)).aestronglyMeasurable
  obtain ⟨B,_,hB⟩ := correction_bound ha
  have hbound (n y) : ‖F n y‖ ≤ (B * ‖v‖) * deficit α f y :=
    integrand_bound hm (hB _ (hpos n) i) v y
  have ht (y : Point) : Tendsto (fun n => F n y) atTop (𝓝 (moment α f i v y)) := by
    refine tendsto_const_nhds.congr' ?_
    by_cases hy : y = 0
    · simp [F,g,hy,moment]
    have hr := Terminal.radius_pos hy
    filter_upwards [hs.eventually (Ioo_mem_nhdsGT (half_pos hr))] with n hn
    have hh := correction_eq_physical α (hpos n) identity_radius i
      (z := -y) (by rw [radius_neg]; linarith only [hn.2])
    unfold F k g moment
    rw [hh.fderiv.eq_of_nhds]
  have hlim : ∀ᵐ y ∂(volume : Measure Point),
      Tendsto (fun n => F n y) atTop (𝓝 (moment α f i v y)) := Eventually.of_forall ht
  have hi := (deficit_integrable ha hu hf hm).const_mul (B * ‖v‖)
  refine ⟨hi.mono' (aestronglyMeasurable_of_tendsto_ae atTop hmeas hlim)
    (Eventually.of_forall fun y => le_of_tendsto (ht y).norm
      (Eventually.of_forall fun n => hbound n y)),?_⟩
  have hconv := tendsto_integral_of_dominated_convergence _ hmeas hi
    (fun n => Eventually.of_forall (hbound n)) hlim
  rw [he]
  refine tendsto_nhds_unique ((direction_limit ha hu hg i v).comp hs) (hconv.congr' ?_)
  refine Eventually.of_forall fun n => ?_
  rw [Function.comp_apply,exterior_fderiv ha (hpos n) identity_radius hg.1.continuous.measurable hA]
  simp only [F,k,zero_sub]

end GsqgSingular.StripLimit.MaxKernel
