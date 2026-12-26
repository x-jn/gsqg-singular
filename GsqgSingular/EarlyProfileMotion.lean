/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfilePulse
public import GsqgSingular.EarlyEnergyMixed

@[expose] public section

/-!
# The localized example is genuinely time dependent

At the centre height of the added pulse the vertical derivative
vanishes. The horizontal derivative equals minus the amplitude
at some point with positive abscissa. The nearly unit horizontal
velocity then gives an explicit one-sided time derivative there.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace GsqgSingular.EarlyProfile.Example
open GlobalEnergy (step axis)
open StripTimes (q q_pos q_ge_one)
open PV.Convolution (taper taper_one taper_zero)

variable {α c C l S : ℝ} {W : Path}

theorem horizontal_slice (a x : ℝ) : terminal a (x,17/16) = a*taper x := by
  have hy := base_zero (y := 17/16) (by norm_num)
  have h0 := taper_one (t := 0) (by norm_num)
  simp [terminal,layer,pulse,hy,h0]

theorem vertical_flat (a x : ℝ) : step 1 true (terminal a) (x,17/16) = 0 := by
  have h := EarlyEnergy.path_along ((terminal_smooth a).differentiable (by simp))
    true (x,17/16) 0
  simp only [zero_smul,add_zero] at h
  refine h.unique ((hasDerivAt_const (0:ℝ) (a*taper x)).congr_of_eventuallyEq ?_)
  let f := fun r : ℝ => 16*((17/16+r)^2 - (17/16)^2)
  have hf : Continuous (fun r => ‖f r‖) := by unfold f; fun_prop
  have hg : Continuous (fun r : ℝ => 17/16+r) := continuous_const.add continuous_id
  filter_upwards [(hf.tendsto 0).eventually
    (gt_mem_nhds (by norm_num [f] : ‖f 0‖ < 1/2)),
    (hg.tendsto 0).eventually (lt_mem_nhds (by norm_num : (1:ℝ) < 17/16+0))] with r hr hr'
  change ‖f r‖ < 1/2 at hr
  change (1:ℝ) < 17/16+r at hr'
  have hz : base (17/16+r) = 0 := base_zero (hr'.le.trans (le_abs_self _))
  have he : ((x,17/16) : Point) + r • axis true = (x,17/16+r) := by
    ext <;> simp [axis]
  change terminal a _ = a*taper x
  rw [he]
  have h1 : taper (16*((17/16+r)^2 - (17/16)^2)) = 1 := taper_one hr.le
  simp only [terminal,Pi.add_apply,layer,hz,zero_add,Pi.smul_apply,smul_eq_mul,pulse,
    h1,mul_one]

theorem pulse_gradient (a : ℝ) :
    ∃ x ∈ Ioo (0:ℝ) 1, ∀ v : Point,
      fderiv ℝ (terminal a) (x,17/16) v = -a*v.1 := by
  have hd (r : ℝ) : HasDerivAt (fun y : ℝ => terminal a (y,17/16))
      (step 1 false (terminal a) (r,17/16)) r := by
    have he (y : ℝ) : ((0,17/16) : Point) + y • axis false = (y,17/16) := by
      ext <;> simp [axis]
    simpa only [he] using! EarlyEnergy.path_along
      ((terminal_smooth a).differentiable (by simp)) false (0,17/16) r
  obtain ⟨x,hx,hg⟩ := exists_hasDerivAt_eq_slope (fun r : ℝ => terminal a (r,17/16))
    (fun r => step 1 false (terminal a) (r,17/16)) zero_lt_one
    ((terminal_smooth a).continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    (fun r _ => hd r)
  rw [horizontal_slice,horizontal_slice,taper_zero (t := 1) (by norm_num),
    taper_one (t := 0) (by norm_num),mul_zero,mul_one,sub_zero,div_one,zero_sub] at hg
  refine ⟨x,hx,?_⟩
  intro v
  have he : v = v.1 • axis false + v.2 • axis true := by ext <;> simp [axis]
  calc
    _ = v.1 • step 1 false (terminal a) (x,17/16) +
        v.2 • step 1 true (terminal a) (x,17/16) := by
      simp only [step,one_smul]
      rw [← map_smul,← map_smul,← map_add,← he]
    _ = _ := by rw [hg,vertical_flat,smul_zero,add_zero,smul_eq_mul,mul_comm]

theorem NearShear.fast (hl : 0 < l) (hv : NearShear α C l S W) (hS : 0 ≤ S)
    {x : ℝ} (hx : 0 ≤ x) :
    1 < (active α C l W S (x,17/16)).1 := by
  have hc := (norm_fst_le _).trans (hv.2 S (right_mem_Icc.mpr hS) (x,17/16))
  rw [Real.norm_eq_abs,Prod.fst_sub] at hc
  change |(active α C l W S (x,17/16)).1 -
    (2*MovingFrame.chi (mat l) (1,0)*x + MovingFrame.shear (mat l) (1,0)*(17/16))| ≤ _ at hc
  rw [mat_chi,mat_shear,one_mul] at hc
  have ht : 1/(100*q l) ≤ 1/100 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith only [q_ge_one l])
  have hs : 0 ≤ slope l := by unfold slope; positivity
  linarith only [(abs_le.mp hc).1,ht,mul_nonneg hs hx]

def Motion (c l S : ℝ) (W : Path) : Prop :=
  ∃ x ∈ Ioo (0:ℝ) 1, ∃ b, amplitude c l < b ∧
    HasDerivWithinAt (fun t => W t (x,17/16)) b (Iic S) S

theorem Realized.motion (hl : 0 < l) (hr : Realized α c C l S W) (hv : NearShear α C l S W) :
    Motion c l S W := by
  obtain ⟨x,hx,hd⟩ := pulse_gradient (amplitude c l)
  obtain ⟨hS,_,_,hg,_,_,_,ht,_⟩ := hr
  have he := (ht S (right_mem_Icc.mpr hS.1.le) (x,17/16)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsLE hS.1)
  refine ⟨x,hx,_,?_,he⟩
  rw [hg,hd,neg_mul,neg_neg]
  simpa only [mul_one] using mul_lt_mul_of_pos_left (hv.fast hl hS.1.le hx.1.le)
    (show 0 < amplitude c l from Real.exp_pos _)


theorem Motion.differs (h : Motion c l S W) {t : ℝ} (ht : t < S) :
    ∃ r ∈ Ico t S, W r ≠ W S := by
  obtain ⟨x,_,b,hb,hd⟩ := h
  by_contra! hn
  have h₀ : HasDerivWithinAt (fun r => W r (x,17/16)) 0 (Icc t S) S := by
    refine (hasDerivWithinAt_const _ _ (W S (x,17/16))).congr ?_ rfl
    intro r hr
    rcases hr.2.eq_or_lt with h | h
    · rw [h]
    · exact congrFun (hn r ⟨hr.1,h⟩) _
  have hD := uniqueDiffOn_Icc ht S (right_mem_Icc.mpr ht.le)
  have hz := ((hd.mono (show Icc t S ⊆ Iic S from fun _ h => h.2)).derivWithin hD).symm.trans
    (h₀.derivWithin hD)
  exact (lt_trans (show 0 < amplitude c l from Real.exp_pos _) hb).ne' hz

/-- An exact derivative value on every time slice. The upper endpoint
of the segment lies outside the support of both scalar fields. -/
theorem PulsePath.vertical_drop (hp : PulsePath α c C l S W)
    (hr : Realized α c C l S W) {t : ℝ} (ht : t ∈ Icc 0 S) (hm : Margins (W t)) :
    ∃ z : Point, 1 < z.2 ∧ step 1 true ((W-slow) t) z = -10 * amplitude c l := by
  obtain ⟨X,_,_,h⟩ := hp
  obtain ⟨hy,_,hx⟩ := h t ht
  let y := X t
  let u := (W-slow) t
  have hy' : 1 < y.2 := by unfold y; linarith only [(abs_le.mp hy).2]
  have hz : 115/100 ≤ |(y + (1/10:ℝ) • axis true).2| := by
    refine le_trans ?_ (le_abs_self _)
    change 115/100 ≤ (X t).2 + (1/10:ℝ)*1
    linarith only [(abs_le.mp hy).2]
  have he : u (y + (1/10:ℝ) • axis true) = 0 := by
    let z := y + (1/10:ℝ) • axis true
    have hslow : slow t z = 0 := base_zero (y := z.2) (by linarith only [hz])
    change W t z - slow t z = 0
    rw [hm.2 z hz,hslow,sub_self]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hreg⟩ := hr
  have hd : Differentiable ℝ u := (((hreg 0).2.2.2.1).1 t ht).differentiable (by simp)
  obtain ⟨r,hr',hs⟩ := exists_hasDerivAt_eq_slope (fun q : ℝ => u (y + q • axis true))
    (fun q => step 1 true u (y + q • axis true)) (by norm_num : (0:ℝ) < 1/10)
    (hd.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
    (fun q _ => EarlyEnergy.path_along hd true y q)
  refine ⟨y + r • axis true,?_,?_⟩
  · change 1 < y.2 + r*1
    linarith only [hy',hr'.1]
  · change step 1 true u _ = _
    change u y = amplitude c l at hx
    rw [hs,he,zero_smul,add_zero,hx,sub_zero]
    ring

end GsqgSingular.EarlyProfile.Example
