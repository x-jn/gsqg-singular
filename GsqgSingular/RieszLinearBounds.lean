/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszLinearMatrix

@[expose] public section

/-!
# Bounds for the periodic first harmonic

The exact integral of the periodic block is the multiplier at vertical
frequency zero. Differentiation of the potential in displacement
coordinates moves all derivatives to the smooth density.
-/

noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology ContDiff
namespace GsqgSingular.Riesz

variable {α L k B q : ℝ} {g : ℝ → ℝ} {F : ℝ → ℂ}

theorem periodicBlock_nonneg (hq : q ∈ Ioo (0:ℝ) 1) (L k y : ℝ) :
    0 ≤ periodicBlock q L k y :=
  tsum_nonneg fun _ => block_nonneg hq _ _

theorem periodicBlock_mass (ha : 1 < α) (hu : α < 2) (hL : 0 < L) (hk : 0 < k) :
    (∫ y in segment L, periodicBlock (α-1) L k y) = k ^ (α-2) := by
  have hq : α-1 ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have h := periodicBlock_transform hq hL (δ:=2*π/L) (div_mul_cancel₀ _ hL.ne') hk.ne' 0
  simp only [Int.cast_zero,mul_zero,wave,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,
    integral_complex_ofReal,Complex.ofReal_inj] at h
  rw [h,multiplier,ite_eq_right (fun e => hk.ne' e.1),zero_pow (by decide : 2 ≠ 0),
    add_zero,← rpow_natCast_mul hk.le]
  congr 1
  norm_num
  ring

def foldedAction (α L k : ℝ) (g : ℝ → ℝ) (Y : ℝ) :=
  ∫ t in segment L, periodicBlock (α-1) L k t * g (Y-t)

theorem foldedAction_eq (hL : 0 < L) (hp : Function.Periodic g L) (α k Y : ℝ) :
    foldedAction α L k g Y = ∫ y in segment L, periodicBlock (α-1) L k (Y-y) * g y := by
  let f := fun t => periodicBlock (α-1) L k t * g (Y-t)
  have hh : Function.Periodic f L := by
    intro x
    dsimp only [f]
    rw [periodicBlock,periodFold_periodic,← sub_sub,hp.sub_eq]
  simpa only [f,sub_sub_cancel] using! (GraphLevel.integral_flip hL hh Y).symm

theorem modeRe_eq (ha : 1 < α) (hu : α < 2) (hL : 0 < L) (hk : k ≠ 0)
    (hp : Function.Periodic F L) (hc : Continuous F) :
    modeRe α L k F = foldedAction α L k (fun y => (F y).re) := by
  funext Y
  rw [foldedAction_eq hL (fun x => congrArg Complex.re (hp x))]
  refine (integral_re (profileMode_integrable ha hu hL hk hc Y)).symm.trans ?_
  exact integral_congr_ae (Eventually.of_forall fun y => Complex.re_ofReal_mul _ _)

theorem modeIm_eq (ha : 1 < α) (hu : α < 2) (hL : 0 < L) (hk : k ≠ 0)
    (hp : Function.Periodic F L) (hc : Continuous F) :
    modeIm α L k F = foldedAction α L k (fun y => (F y).im) := by
  funext Y
  rw [foldedAction_eq hL (fun x => congrArg Complex.im (hp x))]
  refine (integral_im (profileMode_integrable ha hu hL hk hc Y)).symm.trans ?_
  exact integral_congr_ae (Eventually.of_forall fun y => Complex.im_ofReal_mul _ _)

theorem foldedAction_bound (ha : 1 < α) (hu : α < 2) (hL : 0 < L) (hk : 0 < k)
    (hb : ∀ y, |g y| ≤ B) (Y : ℝ) :
    |foldedAction α L k g Y| ≤ k^(α-2) * B := by
  have hq : α-1 ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  rw [foldedAction,← Real.norm_eq_abs,← periodicBlock_mass ha hu hL hk,← integral_mul_const]
  apply norm_integral_le_of_norm_le ((periodicBlock_integrable hq hL hk.ne').mul_const B)
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (periodicBlock_nonneg hq _ _ _)]
  exact mul_le_mul_of_nonneg_left (hb _) (periodicBlock_nonneg hq _ _ _)

theorem foldedAction_deriv (ha : 1 < α) (hu : α < 2) (hL : 0 < L) (hk : k ≠ 0)
    (hg : ContDiff ℝ ∞ g) :
    deriv (foldedAction α L k g) = foldedAction α L k (deriv g) := by
  funext Y
  have hq : α-1 ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  let b := periodicBlock (α-1) L k
  have hi : IntegrableOn b (segment L) := periodicBlock_integrable hq hL hk
  have hf (x : ℝ) : IntegrableOn (fun y => b y * g (x-y)) (segment L) :=
    hi.mul_continuousOn (hg.continuous.comp (continuous_const.sub continuous_id)).continuousOn
      isCompact_Icc
  have hc := ((contDiff_infty_iff_deriv.mp hg).2).continuous
  have hf' : IntegrableOn (fun y => b y * deriv g (Y-y)) (segment L) :=
    hi.mul_continuousOn (hc.comp (continuous_const.sub continuous_id)).continuousOn isCompact_Icc
  obtain ⟨M,hM⟩ := (show IsCompact (Icc (Y-1-L/2) (Y+1+L/2)) from isCompact_Icc).exists_bound_of_continuousOn
    hc.continuousOn
  have hN : Ioo (Y-1) (Y+1) ∈ 𝓝 Y := Ioo_mem_nhds (by linarith) (by linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun x y => b y * g (x-y)) (F':=fun x y => b y * deriv g (x-y)) hN
    (Eventually.of_forall fun x => (hf x).aestronglyMeasurable)
    (hf Y) hf'.aestronglyMeasurable ?_ (hi.norm.mul_const M) ?_).2.deriv
  · filter_upwards [ae_restrict_mem (measurableSet_Icc (a:=-(L/2)) (b:=L/2))] with y hy x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM (x-y) ⟨by linarith [hy.2,hx.1],
      by linarith [hy.1,hx.2]⟩) (norm_nonneg _)
  · filter_upwards with y x _
    simpa using (((hg.differentiable (by simp) (x-y)).hasDerivAt.comp x
      ((hasDerivAt_id' x).sub_const y)).const_mul (b y))

theorem harmonic_action_bounds (ha : 1 < α) (hu : α < 2) (hL : 0 < L) (hk : 0 < k)
    (hp : Function.Periodic F L) (hc : ContDiff ℝ ∞ F) {A D : ℝ}
    (hb : ∀ y, |(F y).re| ≤ B)
    (hd : ∀ y, |deriv (fun t => (F t).im) y| ≤ A)
    (hh : ∀ y, |deriv (deriv (fun t => (F t).re)) y| ≤ D) (Y : ℝ) :
    |modeRe α L k F Y| ≤ k^(α-2)*B ∧
    |deriv (modeIm α L k F) Y| ≤ k^(α-2)*A ∧
    |deriv (deriv (modeRe α L k F)) Y| ≤ k^(α-2)*D := by
  have hr : ContDiff ℝ ∞ (fun t => (F t).re) := Complex.reCLM.contDiff.comp hc
  have hi : ContDiff ℝ ∞ (fun t => (F t).im) := Complex.imCLM.contDiff.comp hc
  rw [modeRe_eq ha hu hL hk.ne' hp hc.continuous,modeIm_eq ha hu hL hk.ne' hp hc.continuous,
    foldedAction_deriv ha hu hL hk.ne' hi,foldedAction_deriv ha hu hL hk.ne' hr,
    foldedAction_deriv ha hu hL hk.ne' ((contDiff_infty_iff_deriv.mp hr).2)]
  exact ⟨foldedAction_bound ha hu hL hk hb Y,foldedAction_bound ha hu hL hk hd Y,
    foldedAction_bound ha hu hL hk hh Y⟩

end GsqgSingular.Riesz
