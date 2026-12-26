/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfileInfluence
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

/-!
# Generation of a perturbation outside its terminal support

At a fixed observation point, the slow layer has a nonzero derivative
while the added pulse is identically zero in a neighborhood. The
unregularized localized velocity has a strictly negative vertical
component there. This causes a strictly negative time derivative of
the correction. The shear and the motion of the slow layer contribute
nothing to that derivative.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace GsqgSingular.EarlyProfile.Example
open EarlyKernel (kc εc εc_pos εc_le Kd Kd_add)
open PacketBudget (radius radius_pos mass_pos)
open StripTimes (q q_pos)
open TimeChange (longitudinal transverse speed)

variable {α c C l y a d S : ℝ} {W : Path}

theorem decreasing_level : ∃ y ∈ Ioo (86/100:ℝ) 1, deriv base y < 0 := by
  obtain ⟨y,hy,hd⟩ := exists_hasDerivAt_eq_slope base (deriv base)
    (by norm_num : (86/100:ℝ) < 1) base_smooth.continuous.continuousOn
    (fun r _ => (base_smooth.differentiable (by simp) r).hasDerivAt)
  refine ⟨y,hy,?_⟩
  rw [hd,base_zero (y := 1) (by norm_num),base_one (by norm_num)]
  norm_num

theorem outside_gradient (a y : ℝ) (v : Point) :
    fderiv ℝ (terminal a) (2,y) v = deriv base y * v.2 := by
  have he : terminal a =ᶠ[𝓝 ((2,y) : Point)] layer base := by
    filter_upwards [(continuous_fst.tendsto ((2,y) : Point)).eventually
      (lt_mem_nhds (by norm_num : (1:ℝ) < 2))] with z hz
    exact terminal_match _ ((show (1:ℝ) < z.1 from hz).le.trans (le_abs_self _))
  have hh := (base_smooth.differentiable (by simp) y).hasFDerivAt.comp ((2,y) : Point)
    (hasFDerivAt_snd (𝕜 := ℝ) (p := ((2,y) : Point)))
  rw [he.fderiv_eq]
  change fderiv ℝ (base ∘ Prod.snd) ((2,y) : Point) v = _
  rw [hh.fderiv,ContinuousLinearMap.comp_apply]
  exact fderiv_eq_deriv_mul

theorem full_normal (ha : 1 < α) (hb : α < 2) (hd : 16 ≤ d) (ha' : 0 < a)
    (hy : y ∈ Ioo (86/100:ℝ) 1) :
    (Kd α d (terminal a) (2,y)).2 < 0 := by
  have hd' : 0 < d := by linarith
  have hs : ContDiff ℝ 1 (layer base) := (base_smooth.comp contDiff_snd).of_le (by simp)
  have hp : ContDiff ℝ 1 (a • pulse) :=
    ((contDiff_const (c := a)).smul pulse_smooth).of_le (by simp)
  rw [terminal,Kd_add ha hb hd' hs hp,Pi.add_apply,Prod.snd_add,
    layer_normal ha hb hd' (base_smooth.of_le (by simp)),zero_add,
    ← conv_equals_principal ha hd zero_lt_one le_rfl a hy]
  exact nonlocal_velocity ha hb hd zero_lt_one le_rfl ha' hy

def fullDrift (α l : ℝ) (W : Path) : Velocity := fun t x =>
  affine (longitudinal (frame l)) (transverse (frame l)) t x +
  speed α (q l*1) (l^40) (frame l).g t • Kd α (radius α 20 l) (W t) x

theorem Realized.active_eq (ha : 1 < α) (hb : α < 2) (hd : 16 ≤ radius α 20 l)
    (hR : 2 ≤ innerRadius α l) (hr : Realized α c C l S W)
    (hy : y ∈ Ioo (86/100:ℝ) 1) :
    active α C l W S (2,y) = fullDrift α l W S (2,y) := by
  have hξ : cutoff (innerRadius α l) 2 = 1 := cutoff_one (by linarith)
    (by rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]; exact hR)
  have hg := hr.2.2.2.1
  have hs : ContDiff ℝ 1 (layer base) := (base_smooth.comp contDiff_snd).of_le (by simp)
  have hp : ContDiff ℝ 1 (amplitude c l • pulse) :=
    ((contDiff_const (c := amplitude c l)).smul pulse_smooth).of_le (by simp)
  have he := conv_equals_principal ha hd (εc_pos α (PacketBudget.mass C l))
    (εc_le hb (mass_pos C l).le) (amplitude c l) hy
  simp only [active,movingDrift,driftEarly,regularized,velocity,background,Pi.add_apply,
    Pi.zero_apply,Pi.smul_apply,add_zero,slow,hξ,mul_one,fullDrift,hg,terminal,add_sub_cancel_left,
    he,Kd_add ha hb (radius_pos _ _ _) hs hp,smul_add,add_assoc]

def NonlocalMotion (α C l S y : ℝ) (W : Path) : Prop :=
  (W-slow) S (2,y) = 0 ∧
    (Kd α (radius α 20 l) (W S) (2,y)).2 < 0 ∧
    defect α C l W S (2,y) = 0 ∧
    ∃ b < 0, HasDerivWithinAt (fun t => (W-slow) t (2,y)) b (Iic S) S

theorem Realized.nonlocal_motion (ha : 1 < α) (hb : α < 2) (hd : 16 ≤ radius α 20 l)
    (hR : 2 ≤ innerRadius α l) (hr : Realized α c C l S W)
    (hy : y ∈ Ioo (86/100:ℝ) 1) (hbase : deriv base y < 0) :
    NonlocalMotion α C l S y W := by
  have hact := hr.active_eq ha hb hd hR hy
  obtain ⟨hS,_,_,hg,_,_,_,ht,_⟩ := hr
  have hn : (Kd α (radius α 20 l) (W S) (2,y)).2 < 0 := by
    rw [hg]
    exact full_normal ha hb hd (Real.exp_pos _) hy
  have hp : 0 < speed α (q l*1) (l^40) (frame l).g S :=
    TimeChange.speed_pos α (mul_pos (q_pos _) zero_lt_one)
      ((frame l).positive _ (right_mem_Icc.mpr (hS.1.trans hS.2).le))
      ((frame l).positive _ (Ioo_subset_Icc_self hS))
  have hv : (active α C l W S (2,y)).2 < 0 := by
    rw [hact,fullDrift,Prod.snd_add,Prod.smul_snd,smul_eq_mul]
    exact (zero_add _).trans_lt (mul_neg_of_pos_of_neg hp hn)
  have hdt := ((ht S (right_mem_Icc.mpr hS.1.le) (2,y)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsLE hS.1)).sub_const (base y)
  refine ⟨?_,hn,?_,_,?_,hdt⟩
  · change W S (2,y) - layer base (2,y) = 0
    rw [hg,terminal_match _ (by norm_num),sub_self]
  · rw [defect,rightHandSide,hact]
    exact neg_add_cancel _
  rw [hg,outside_gradient]
  exact neg_lt_zero.mpr (mul_pos_of_neg_of_neg hbase hv)

theorem NonlocalMotion.spread (h : NonlocalMotion α C l S y W) :
    ∀ᶠ r in 𝓝[<] S, 0 < (W-slow) r (2,y) := by
  obtain ⟨hz,_,_,b,hb,hd⟩ := h
  have he := hd.limsup_slope_le hb
  rw [Iic_sdiff_right] at he
  filter_upwards [he,self_mem_nhdsWithin] with r hr hmem
  rw [slope_def_field,hz,sub_zero] at hr
  have hn : r-S < 0 := sub_neg.mpr hmem
  rcases div_neg_iff.mp hr with h | h
  · exact h.1
  · linarith only [h.2,hn]

theorem NonlocalMotion.occurs (h : NonlocalMotion α C l S y W)
    {r : ℝ} (hr : r < S) :
    ∃ t ∈ Ioo r S, 0 < (W-slow) t (2,y) := by
  have ha : ∀ᶠ t in 𝓝[<] S, r < t :=
    (eventually_gt_nhds hr).filter_mono nhdsWithin_le_nhds
  have hb : ∀ᶠ t in 𝓝[<] S, t < S := self_mem_nhdsWithin
  obtain ⟨t,ht,ht',hv⟩ := (ha.and (hb.and h.spread)).exists
  exact ⟨t,⟨ht,ht'⟩,hv⟩

theorem nonlocal_level (ha : 1 < α) (hb : α < 2) :
    ∃ y ∈ Ioo (86/100:ℝ) 1, ∀ᶠ l : ℝ in atTop, ∀ c C S W,
      Realized α c C l S W → NonlocalMotion α C l S y W := by
  obtain ⟨y,hy,hy'⟩ := decreasing_level
  refine ⟨y,hy,?_⟩
  filter_upwards [radii_budget ha hb 1,
    PacketBudget.radius_large (zero_lt_one.trans ha) hb (by norm_num : (1:ℝ) ≤ 20)
      (by norm_num : (0:ℝ) < 1/16) 0] with l hr hd c C S W hw
  rw [Real.rpow_zero] at hd
  have hd' : 16 ≤ radius α 20 l := by linarith only [hd]
  have hR : 2 ≤ innerRadius α l := by
    have h := hr.2.2.2.1
    rw [Real.rpow_one] at h
    linarith only [hd',h,radius_pos α 40 l,q_pos l]
  exact hw.nonlocal_motion ha hb hd' hR hy hy'

/-- Nonlocal spreading at a fixed macroscopic location for a selected
family. The time derivative is calculated from the exact trace and
does not require any of the weighted energy estimates. -/
theorem spreading_example (ha : 1 < α) (hb : α < 2) (hc : 0 < c) (C : ℝ) :
    ∃ y ∈ Ioo (86/100:ℝ) 1, ∃ (S : ℝ → ℝ) (W : ℝ → Path),
      ∀ᶠ l in atTop, Realized α c C l (S l) (W l) ∧
        NonlocalMotion α C l (S l) y (W l) ∧
        ∀ r < S l, ∃ t ∈ Ioo r (S l), 0 < ((W l)-slow) t (2,y) := by
  obtain ⟨y,hy,hh⟩ := nonlocal_level ha hb
  obtain ⟨S,W,hs⟩ := selection ha hb hc C
  refine ⟨y,hy,S,W,?_⟩
  filter_upwards [hh,hs] with l ht hw
  have hv := ht _ _ _ _ hw
  exact ⟨hw,hv,fun _ hr => hv.occurs hr⟩

end GsqgSingular.EarlyProfile.Example
