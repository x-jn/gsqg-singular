/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszSteady
public import GsqgSingular.FirstProfileHarmonic
public import GsqgSingular.FirstProfileAssembly

@[expose] public section

/-!
# The periodic shear entry in the physical first-strip matrix

The correction is of order δ^(α+1). Its extra power comes from pairing
opposite rows before bounding. The proof works directly with the
periodized derivative of the compact strip.
-/

noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology ContDiff
namespace GsqgSingular.Riesz

variable {α ε δ L R : ℝ} {φ : ℝ → ℝ}

def steadySlope (φ : ℝ → ℝ) (α L : ℝ) := deriv (shear φ α L) 0

theorem steady_slope (ha : 1 < α) (hu : α < 2) (hL : 10*π < L)
    (s : Band.Scales (α-1) R ε) (p : Band.Bump ε φ) :
    HasDerivAt (shear φ α L) (steadySlope φ α L) 0 ∧
    |steadySlope φ α L - Band.beta (Band.density φ) (α-1)| ≤
      (20*Cboth α 2 * (2*π)^(α+1)) * L^(-(α+1)) := by
  let _ := p.probability
  have he : ε ≤ 1/4 := by linarith [s.thin]
  have hd := shearError_vertical ha hu he p.profile hL (y:=0) (by norm_num) 0
  have hb := shearError_bound ha hu he p.profile hL (y:=0) (by norm_num) 1
  have h₀ := (Band.beta_integral s p.profile).2
  simp only [iteratedDeriv_zero,zero_add,iteratedDeriv_one] at hd hb
  have h := hd.add h₀
  have heq : shearError (Band.density φ) α L + Band.U (Band.density φ) (α-1) = shear φ α L := by
    funext t
    rw [Pi.add_apply,shearError,sub_add_cancel,shear]
  rw [heq] at h
  constructor
  · exact h.differentiableAt.hasDerivAt
  rw [steadySlope,h.deriv,add_sub_cancel_right,show -(α+1) = -(α-1)-2 by ring]
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans hb

theorem steady_matrix (ha : 1 < α) (hu : α < 2) (hL : 10*π < L) (hδ : 0 < δ)
    (hper : δ*L = 2*π) (s : Band.Scales (α-1) R ε) (p : Band.Bump ε φ) (v : Point) :
    fderiv ℝ (steadyVelocity φ α L δ) 0 v = (steadySlope φ α L * v.2,0) := by
  have h' : 10 < L := by linarith [two_le_pi]
  have hr : ContDiff ℝ ∞ (steadyVelocity φ α L δ) := by
    rw [steady_eq ha hu h' hδ hper s.thin p]
    exact Synthesis.velocity_smooth hu.le (steady_smooth h' hδ hper s.thin p)
  let r := fun t : ℝ => t • v
  have hγ : HasDerivAt r v 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const v
  have h₀ : r 0 = 0 := zero_smul _ _
  have hh := (hr.differentiable (by simp) (r 0)).hasFDerivAt.comp_hasDerivAt 0 hγ
  rw [h₀] at hh
  let g := fun t : ℝ => (t*v.2)/δ
  have hg : HasDerivAt g (v.2/δ) 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const v.2).div_const δ
  have hs : HasDerivAt (shear φ α L) (steadySlope φ α L) (g 0) := by
    simp only [g,zero_mul,zero_div]
    exact (steady_slope ha hu hL s p).1
  have hk := ((hs.comp 0 hg).const_mul δ).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ))
  rw [show δ * (steadySlope φ α L * (v.2/δ)) = steadySlope φ α L * v.2 by field_simp] at hk
  exact hh.unique hk

theorem flat_eq_column (hpos : 0 < L) (hL : 10 < L) (δ : ℝ)
    (he : ε ≤ 1/10) (p : Band.Bump ε φ) :
    FirstProfile.flat hpos δ (GraphLevel.signedDensity φ) = column δ (background φ L) := by
  funext z
  rw [FirstProfile.flat,FirstProfile.profile_eq_tail,GraphLevel.tail_signedDensity p he,
    column,inv_mul_eq_div,background]
  obtain ⟨i,hi⟩ := GraphLevel.center_translates hpos (z.2/δ)
  have hh : |GraphLevel.center hpos (z.2/δ)| < L/2+1 :=
    lt_of_le_of_lt (GraphLevel.abs_center _ _) (by linarith)
  rw [← central_fold hL (b_supported he p) hh,← hi,(periodFold_periodic _ _).sub_zsmul_eq]

theorem flat_velocity (ha : 1 < α) (hu : α < 2) (hpos : 0 < L) (hL : 10 < L)
    (hδ : 0 < δ) (hper : δ*L = 2*π) (he : ε ≤ 1/10) (p : Band.Bump ε φ) :
    Synthesis.velocity α (δ^α • FirstProfile.flat hpos δ (GraphLevel.signedDensity φ)) =
      steadyVelocity φ α L δ := by
  rw [flat_eq_column hpos hL δ he p]
  let f := δ^α • column δ (background φ L)
  have hp : Periodic (column δ (background φ L)) :=
    column_periodic hδ hper (periodFold_periodic _ _)
  have hs : SmoothPeriodic f :=
    ⟨contDiff_const.mul (column_smooth δ (background_smooth hL he p)),
      fun x k => congrArg (fun y => δ^α*y) (hp x k)⟩
  have hh : steadyScalar φ α L δ = fun z => f z - δ^α*centralMean φ L := by
    funext z
    rw [steadyScalar,mul_sub]
    rfl
  rw [steady_eq ha hu hL hδ hper he p]
  have h₂ : SmoothPeriodic (steadyScalar φ α L δ) := steady_smooth hL hδ hper he p
  exact FourierUnique.velocity_unique (Synthesis.velocity_smooth hu.le hs).continuous
    (Synthesis.velocity_smooth hu.le h₂).continuous (Synthesis.velocity_periodic _ _)
    (Synthesis.velocity_periodic _ _) (f:=steadyScalar φ α L δ)
    (by
      rw [hh]
      exact Shift.velocity_sub_const hs.1.continuous (Synthesis.velocity_law hu.le hs) _) (Synthesis.velocity_law hu.le h₂)

theorem baseShear_sharp (ha : 1 < α) (hu : α < 2) (hpos : 0 < L) (hL : 10*π < L)
    (hδ : 0 < δ) (hper : δ*L = 2*π)
    (s : Band.Scales (α-1) R ε) (p : Band.Bump ε φ) :
    |FirstProfile.baseShear α δ (FirstProfile.flat hpos δ (GraphLevel.signedDensity φ)) -
      Band.beta (Band.density φ) (α-1)| ≤ 20*Cboth α 2 * δ^(α+1) := by
  have he : δ = 2*π/L := (eq_div_iff hpos.ne').mpr hper
  rw [FirstProfile.baseShear,Stretch.entries,FirstProfile.jac,
    flat_velocity ha hu hpos (by linarith [two_le_pi]) hδ hper s.thin p]
  simp only [steady_matrix ha hu hL hδ hper s p,mul_one]
  refine (steady_slope ha hu hL s p).2.trans_eq ?_
  rw [he,div_rpow two_pi_pos.le hpos.le,rpow_neg hpos.le,div_eq_mul_inv,mul_assoc]

theorem positive_shear (ha : 1 < α) (hu : α < 2) (s : Band.Scales (α-1) R ε)
    (p : Band.Bump ε φ) :
    ∀ᶠ L : ℝ in atTop, (Band.beta (Band.density φ) (α-1))/2 < steadySlope φ α L := by
  let _ := p.probability
  have hβ := Band.beta_pos s p.profile
  have h := (tendsto_rpow_neg_atTop (show 0 < α+1 by linarith)).const_mul
    (20*Cboth α 2 * (2*π)^(α+1))
  rw [mul_zero] at h
  filter_upwards [eventually_gt_atTop (10*π),h.eventually (gt_mem_nhds (half_pos hβ))]
    with L hL hsmall
  have hbound := (steady_slope ha hu hL s p).2
  linarith [(abs_le.mp hbound).1]

/-- A nonconstant, periodic unforced scalar whose exact velocity shear
is positive at the origin, for every exponent in the singular interval. -/
theorem steady_exists (ha : 1 < α) (hu : α < 2) :
    ∃ (φ : ℝ → ℝ) (ε R : ℝ), Band.Bump ε φ ∧ Band.Scales (α-1) R ε ∧
    ∀ᶠ L : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ*L = 2*π →
      mean (steadyScalar φ α L δ) = 0 ∧ Function.Even (steadyScalar φ α L δ) ∧
      steadyScalar φ α L δ 0 ≠ steadyScalar φ α L δ (0,2*δ) ∧
      (∀ S : ℝ, 0 < S → Solves α (steadyScalar φ α L δ) S (fun _ => steadyScalar φ α L δ)
        (fun _ => steadyVelocity φ α L δ)) ∧
      0 < (fderiv ℝ (steadyVelocity φ α L δ) 0 (0,1)).1 := by
  obtain ⟨R,ε,hε,hscale⟩ := Band.scales_exist (show α-1 ∈ Ioo (0:ℝ) 1 from
    ⟨by linarith,by linarith⟩)
  have s := hscale ε hε le_rfl
  obtain ⟨φ,p⟩ := Band.bump_exists hε
  let _ := p.probability
  refine ⟨φ,ε,R,p,s,?_⟩
  filter_upwards [eventually_gt_atTop (10*π),positive_shear ha hu s p] with L hL hs
  have hL' : 10 < L := by linarith [two_le_pi]
  intro δ hδ hper
  refine ⟨steady_mean hL' hδ hper s.thin p,steady_even _ _ _ _,?_,
    fun S hS => steady_solves ha hu hL' hδ hper s.thin p hS,?_⟩
  · have h₀ : background φ L 0 = 1 :=
      (central_fold hL' (b_supported s.thin p) (by rw [abs_zero]; linarith)).trans
        (p.plateau s.thin (by rw [abs_zero]; linarith [s.thin]))
    have h₂ : background φ L 2 = 0 :=
      (central_fold hL' (b_supported s.thin p) (by norm_num; linarith)).trans
        (b_supported s.thin p 2 (by norm_num))
    simp only [steadyScalar,Prod.snd_zero,zero_div,mul_div_cancel_right₀ _ hδ.ne',h₀,h₂]
    exact fun he => one_ne_zero (sub_left_inj.mp (mul_left_cancel₀ (rpow_pos_of_pos hδ _).ne' he))
  rw [steady_matrix ha hu hL hδ hper s p]
  simpa using (half_pos (Band.beta_pos s p.profile)).trans hs

end GsqgSingular.Riesz
