/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfilePulse
public import GsqgSingular.EarlyKernelPlain

@[expose] public section

/-!
# A strict nonlocal effect of the perturbation

One unit outside the horizontal support, the ordinary convolution and
the principal value agree exactly. Each contribution to the normal
velocity there has the same sign. Both computations use the normalized
Green kernel and the actual support of the pulse.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace GsqgSingular.EarlyProfile.Example
open EarlyKernel (kc kcComp kdComp Kd)
open PV.Convolution (component action taper taper_one)

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

variable {α d ε a y : ℝ} {z : Point}

theorem separation (hy : y ∈ Ioo (86/100:ℝ) 1) (hz : pulse ((2,y)-z) ≠ 0) :
    1 < z.1 ∧ 1 < PV.radius z ∧ PV.radius z ≤ 6 := by
  have h₁ : |2-z.1| < 1 := lt_of_not_ge fun h =>
    hz (pulse_left (x := (2,y)-z) h)
  have h₂ : |y-z.2| < 114/100 := lt_of_not_ge fun h =>
    hz (pulse_high (x := (2,y)-z) h)
  have h : 1 < z.1 := by linarith only [(abs_lt.mp h₁).2]
  have h' : ‖z‖ ≤ 3 := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,abs_le,abs_le]
    obtain ⟨h₃,h₄⟩ := abs_lt.mp h₂
    obtain ⟨h₅,h₆⟩ := abs_lt.mp h₁
    obtain ⟨h₇,h₈⟩ := hy
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  exact ⟨h,h.trans_le ((le_abs_self _).trans
    ((Real.norm_eq_abs z.1).ge.trans ((norm_fst_le _).trans (PV.norm_le_radius _)))),
    (PV.Convolution.radius_le_twice z).trans (by linarith only [h'])⟩

theorem signed_kernel (ha : 1 < α) (hb : α < 2) (hd : 16 ≤ d) (he : 0 < ε)
    (he' : ε ≤ 1) (hy : y ∈ Ioo (86/100:ℝ) 1) (hz : pulse ((2,y)-z) ≠ 0) :
    kcComp α d ε true z < 0 := by
  obtain ⟨hx,hr,hr'⟩ := separation hy hz
  have hrad : 0 < PV.radius z := zero_lt_one.trans hr
  have hin : PV.radius z < d/2 := by linarith
  rw [EarlyKernel.kcComp_eq_kdComp ha d he true (he'.trans_lt hr),
    kdComp,EarlyKernel.outer,PV.Convolution.scaled,
    PV.Convolution.mask_inner (by linarith : 0 < d) (O := .id ℝ Point) (fun _ => rfl) hin,
    Real.one_rpow,one_mul]
  change PV.coefficient α * (PV.radius z ^ (-2-α) * z.1) < 0
  exact mul_neg_of_neg_of_pos (PV.coefficient_neg ha hb) (mul_pos
    (Real.rpow_pos_of_pos hrad _) (zero_lt_one.trans hx))

theorem conv_equals_principal (ha : 1 < α) (hd : 16 ≤ d) (he : 0 < ε) (he' : ε ≤ 1)
    (a : ℝ) (hy : y ∈ Ioo (86/100:ℝ) 1) :
    conv (kc α d ε) (a • pulse) (2,y) = Kd α d (a • pulse) (2,y) := by
  let f : Field := a • pulse
  have hc : Continuous f := continuous_const.smul pulse_smooth.continuous
  have hz : f (2,y) = 0 := by
    simp [f,pulse_left (x := (2,y)) (by norm_num)]
  have hh (i : Bool) :
      component i (conv (kc α d ε) f (2,y)) = component i (Kd α d f (2,y)) := by
    rw [EarlyKernel.Kd_component]
    refine (congrFun (EarlyKernel.conv_eq_action α (by linarith : 0 < d) he hc i) (2,y)).trans ?_
    unfold action
    refine integral_congr_ae (Eventually.of_forall ?_)
    intro z
    by_cases h : pulse ((2,y)-z) = 0
    · rw [hz]
      simp [f,h]
    exact congrArg (fun k : ℝ => k * (f ((2,y)-z) - f (2,y)))
      (EarlyKernel.kcComp_eq_kdComp ha d he i (he'.trans_lt (separation hy h).2.1))
  exact Prod.ext (hh false) (hh true)

theorem nonlocal_velocity (ha : 1 < α) (hb : α < 2) (hd : 16 ≤ d) (he : 0 < ε)
    (he' : ε ≤ 1) (ha' : 0 < a) (hy : y ∈ Ioo (86/100:ℝ) 1) :
    (conv (kc α d ε) (a • pulse) (2,y)).2 < 0 := by
  let f : Field := a • pulse
  let k := kcComp α d ε true
  let x : Point := (2,y)
  let z₀ : Point := x-(0,17/16)
  have hd' : 0 < d := by linarith
  have hf : Continuous f := continuous_const.smul pulse_smooth.continuous
  have hk : Continuous k := (EarlyKernel.kcComp_smooth α d he true).continuous
  have hc : Continuous (fun z => -(k z * f (x-z))) :=
    (hk.mul (hf.comp (continuous_const.sub continuous_id))).neg
  have hi := (EarlyKernel.plain_integrable hk
    (EarlyKernel.kcComp_compact α ε hd' true) hf x).neg
  have hn : 0 ≤ (fun z => -(k z * f (x-z))) := by
    intro z
    change 0 ≤ -(k z * f (x-z))
    by_cases h : pulse (x-z) = 0
    · simp [f,h]
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
      (signed_kernel ha hb hd he he' hy h).le (mul_nonneg ha'.le (pulse_mem _).1))
  have h₀ : pulse (x-z₀) = 1 := by
    have ht := taper_one (t := 0) (by norm_num)
    simp [z₀,pulse,ht]
  have hk₀ : k z₀ < 0 := signed_kernel ha hb hd he he' hy (by rw [h₀]; norm_num)
  have hf₀ : f (x-z₀) = a := by simp [f,h₀]
  have heq := integral_pos_of_integrable_nonneg_ne_zero (x := z₀) hc hi hn
    (neg_ne_zero.mpr (mul_ne_zero hk₀.ne (hf₀.trans_ne ha'.ne')))
  rw [integral_neg] at heq
  have heq' := congrFun (EarlyKernel.conv_component α hd' he hf true) x
  change component true (conv (kc α d ε) f x) < 0
  rw [heq']
  exact neg_pos.mp heq

end GsqgSingular.EarlyProfile.Example
