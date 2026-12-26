/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedDecay

@[expose] public section

/-!
# Sampling the excess over reciprocal stretch
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.Causal.Observed.Turn

open Scales

variable {b c C A K κ D : ℝ} {g B Z f R : ℝ → ℝ}

def LogIntervals (b c C A : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ i t r, 0 ≤ t → t ≤ r → r < T b → T b-t ≤ A*window b 40 i →
    window b 42 (i+1) ≤ T b-r →
    c/window b 39 i*(r-t)-4 ≤ Real.log (g r)-Real.log (g t) ∧
    Real.log (g r)-Real.log (g t) ≤ C/window b 39 i*(r-t)+4

def Late (g B Z f R : ℝ → ℝ) (D t : ℝ) : Prop :=
  0 < g t ∧ Z t/2 ≤ B t ∧ B t ≤ 12*Z t ∧
  HasDerivAt f (B t/(g t)^2) t ∧ 1 ≤ excessAt g f D t ∧
  excessAt g f D t ≤ R t ∧ R t ≤ 2*excessAt g f D t

theorem linear_loss (hb : 0 < b) (hc : 0 < c) (hA : 0 < A) (C : ℝ) :
    ∃ m : ℕ, ∀ᶠ i in atTop, 2*C*L b i + 2*((m:ℝ)+1)*(4-c*A*L b i/2) ≤ 0 := by
  obtain ⟨m,hm⟩ := exists_nat_gt (2*C/(c*A))
  have h₀ : 0 < (m+1:ℝ)*c*A-2*C := by
    have h := (div_lt_iff₀ (mul_pos hc hA)).mp hm
    linarith only [h,mul_pos hc hA]
  refine ⟨m,?_⟩
  filter_upwards [((tendsto_L hb).const_mul_atTop h₀).eventually_ge_atTop (8*((m:ℝ)+1))] with i hi
  linarith only [hi]

theorem sample_slack (hb : 0 < b) (hA : 0 < A) (m : ℝ) :
    Tendsto (fun i => T b-A*window b m i) atTop (𝓝[<] (T b)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun i =>
    sub_lt_self _ (mul_pos hA (window_pos _ _ _))⟩
  simpa only [mul_zero,sub_zero] using
    (tendsto_const_nhds (x := T b)).sub ((tendsto_window hb m).const_mul A)

def gain (c K : ℝ) := Real.exp 8 * (12*K) / c + 1

theorem gain_pos (hc : 0 < c) (hK : 0 < K) : 0 < gain c K := by
  unfold gain
  positivity

theorem sample_low (hb : 0 < b) (hc : 0 < c) (hA : 0 < A) (hK : 0 < K)
    (hL : LogIntervals b c C A g) (hW : LengthWindows b (c/2) (2*C) g)
    (hZ : ZIntervals b A κ K Z)
    (h : ∀ᶠ t in 𝓝[<] (T b), Late g B Z f R D t)
    (hpow : ∀ m : ℕ, ∀ᶠ t in 𝓝[<] (T b), R t^(m+1) ≤ g t) :
    ∀ᶠ i in atTop, R (T b-A*window b 40 i) ≤ 2*gain c K*(L b i)^39 := by
  obtain ⟨m,hm⟩ := linear_loss hb hc hA C
  obtain ⟨l,hl⟩ := StripLimit.large_enough hb (half_pos hA)
  have hs := sample_slack hb hA 40
  filter_upwards [hm,eventually_ge_atTop l,interlace_half hb,hZ,hW,
    hs.eventually (tail_event (h.and (hpow m))),hs.eventually (Ioo_mem_nhdsLT (T_pos b))]
    with i h₀ hi hi' hz hw hp ht
  let t := T b-A*window b 40 i
  let r := T b-A*window b 40 i/2
  have hpos := mul_pos hA (window_pos b 40 i)
  have htr : t ≤ r := by unfold t r; linarith only [hpos]
  have hr : r < T b := sub_lt_self _ (half_pos hpos)
  have hT : 0 ≤ t := ht.1.le
  have he : T b-r = A*window b 40 i/2 := sub_sub_cancel _ _
  have ht' : T b-t = A*window b 40 i := sub_sub_cancel _ _
  have h₁ : window b 42 (i+1) ≤ T b-r := by
    rw [he]
    linarith only [hi',hl i hi,window_pos b 39 i]
  have hh (s) (hs : s ∈ Icc t r) : Late g B Z f R D s :=
    (hp s ⟨hs.1,hs.2.trans_lt hr⟩).1
  have h₃ (s) (hs : s ∈ Icc t r) : B s ≤ 12*K*H b i := by
    have hs' : s ∈ Ico 0 (T b) := ⟨hT.trans hs.1,hs.2.trans_lt hr⟩
    have h₁ := (hz s hs').1 (by linarith only [hs.2,he])
    linarith only [(hh _ hs).2.2.1,h₁]
  have h₄ (s) (hs : s ∈ Icc t r) :
      c/window b 39 i*(s-t)-4 ≤ Real.log (g s)-Real.log (g t) :=
    (hL i t s hT hs.1 (hs.2.trans_lt hr) ht'.le (h₁.trans (sub_le_sub_left hs.2 _))).1
  have h₅ := exponential_gain htr (fun _ hs => (hh _ hs).1) h₃
    (fun _ hs => (hh _ hs).2.2.2.1) h₄ (mul_pos (by positivity) (H_pos _ _))
    (div_pos hc (window_pos _ _ _))
  have h₆ : Real.log (g r) ≤ 2*C*L b i := by
    have hs : T b-r ∈ Ioc 0 (T b) := ⟨sub_pos.mpr hr,sub_le_self _ (hT.trans htr)⟩
    simpa only [sub_sub_cancel] using (hw _ hs).2 h₁
  have hr₀ := hh _ (right_mem_Icc.mpr htr)
  have ht₀ := hh _ (left_mem_Icc.mpr htr)
  have hu : 0 < excessAt g f D r := zero_lt_one.trans_le hr₀.2.2.2.2.1
  have h₇ : (excessAt g f D r)^(m+1) ≤ g r :=
    (pow_le_pow_left₀ hu.le hr₀.2.2.2.2.2.1 _).trans (hp r ⟨htr,hr⟩).2
  have h₈ : c/window b 39 i*(r-t) = c*A*L b i/2 := by
    have he : r-t = A*window b 40 i/2 := by unfold r t; ring
    rw [he,StripLimit.forty_eq]
    have h₁ := window_pos b 39 i
    field_simp
  have h₉ := h₄ r (right_mem_Icc.mpr htr)
  rw [h₈] at h₉
  have h₁₀ := tail_le_one m hu ht₀.1 hr₀.1 h₇
    (by linarith only [h₀,h₆,mul_le_mul_of_nonneg_left h₉ (by positivity : 0 ≤ 2*((m:ℝ)+1))])
  have h₁₁ : Real.exp 8 * (12*K*H b i) / (c/window b 39 i) =
      Real.exp 8 * (12*K)/c * L b i ^ 39 := by
    rw [window,show (39:ℝ)=((39:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    have hp := H_pos b i
    have hL := L_pos b i
    field_simp
  rw [h₁₁] at h₅
  have h₁₂ := ht₀.2.2.2.2.2.2
  rw [excess_add _ _ _ _ r hr₀.1] at h₁₂
  change R t ≤ _
  unfold gain
  linarith only [h₁₂,h₁₀,h₅,one_le_pow₀ (one_lt_L hb i).le (n := 39)]

def payoff (C κ : ℝ) := Real.exp (-(C+4))^2 * κ / 4

theorem payoff_pos (C : ℝ) (hk : 0 < κ) : 0 < payoff C κ := by
  unfold payoff
  positivity

theorem sample_high (hb : 0 < b) (hC : 0 < C) (hA : 0 < A) (hk : 0 < κ)
    (hL : LogIntervals b c C A g) (hZ : ZIntervals b A κ K Z)
    (h : ∀ᶠ t in 𝓝[<] (T b), Late g B Z f R D t) :
    ∀ᶠ i in atTop, payoff C κ*H b (i+1)*window b 39 i ≤ R (T b-window b 39 i) := by
  obtain ⟨l,hl⟩ := StripLimit.large_enough hb hA
  have hs := sample_slack hb zero_lt_one 39
  simp only [one_mul] at hs
  filter_upwards [eventually_ge_atTop l,interlace_half hb,hZ,
    hs.eventually (tail_event h),hs.eventually (Ioo_mem_nhdsLT (T_pos b))]
    with i hi hi' hz hp ht
  let t := T b-window b 39 i
  let r := T b-window b 39 i/2
  have hpos := window_pos b 39 i
  have htr : t ≤ r := by unfold t r; linarith only [hpos]
  have hr : r < T b := sub_lt_self _ (half_pos hpos)
  have hT : 0 ≤ t := ht.1.le
  have he : T b-r = window b 39 i/2 := sub_sub_cancel _ _
  have ht' : T b-t = window b 39 i := sub_sub_cancel _ _
  have hh (s) (hs : s ∈ Icc t r) : Late g B Z f R D s := hp s ⟨hs.1,hs.2.trans_lt hr⟩
  have h₁ (s) (hs : s ∈ Icc t r) : κ*H b (i+1)/2 ≤ B s := by
    have hs' : s ∈ Ico 0 (T b) := ⟨hT.trans hs.1,hs.2.trans_lt hr⟩
    have h₁ := (hz s hs').2 (by linarith only [hs.1,ht'])
    linarith only [(hh _ hs).2.1,h₁]
  have h₂ (s) (hs : s ∈ Icc t r) : Real.log (g s)-Real.log (g t) ≤ C+4 := by
    have h₃ := (hL i t s hT hs.1 (hs.2.trans_lt hr) (ht'.le.trans (hl i hi))
      (by linarith only [hs.2,he,hi'])).2
    refine h₃.trans (add_le_add ?_ le_rfl)
    rw [div_mul_eq_mul_div,div_le_iff₀ hpos]
    exact mul_le_mul_of_nonneg_left (by linarith only [hs.2,he,ht',hpos]) hC.le
  have h₃ := excess_large htr (fun _ hs => (hh _ hs).1) h₁
    (fun _ hs => (hh _ hs).2.2.2.1) h₂ (half_pos (mul_pos hk (H_pos _ _)))
    (zero_le_one.trans (hh _ (right_mem_Icc.mpr htr)).2.2.2.2.1)
  refine le_trans ?_ (h₃.trans (hh _ (left_mem_Icc.mpr htr)).2.2.2.2.2.1)
  rw [show r-t = window b 39 i/2 by unfold t r; ring,payoff]
  exact le_of_eq (by ring)

theorem sample_between (hb : 0 < b) (hc : 0 < c) (hA : 0 < A) (hK : 0 < K)
    (hL : ∀ t r, 0 ≤ t → t ≤ r → r < T b → g t ≤ 2*g r)
    (hZ : ZIntervals b A κ K Z)
    (h : ∀ᶠ t in 𝓝[<] (T b), Late g B Z f R D t)
    (hu : ∀ᶠ i in atTop, R (T b-A*window b 40 i) ≤ 2*gain c K*(L b i)^39) :
    ∃ δ > (0:ℝ), ∀ᶠ i in atTop, ∀ s ∈ Ioo 0 δ, A*window b 40 i ≤ s →
      R (T b-s) ≤ (96*K+16*gain c K)*H b i*s := by
  obtain ⟨a,ha,hs⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp h
  refine ⟨min (T b) (T b-a),lt_min (T_pos b) (sub_pos.mpr ha),?_⟩
  obtain ⟨l,hl⟩ := StripLimit.large_enough hb hA
  filter_upwards [eventually_ge_atTop l,hZ,hu] with i hi hz hu s ht hlow
  let t := T b-s
  let r := T b-A*window b 40 i
  have hpos := mul_pos hA (window_pos b 40 i)
  have htr : t ≤ r := sub_le_sub_left hlow _
  have hr : r < T b := sub_lt_self _ hpos
  have hT : 0 ≤ t := sub_nonneg.mpr (ht.2.le.trans (min_le_left _ _))
  have ha' : a ≤ t := by
    have h := ht.2.trans_le (min_le_right _ _)
    unfold t
    linarith only [h]
  have hh (s) (hw : s ∈ Icc t r) : Late g B Z f R D s :=
    hs (show s ∈ Ico a (T b) from ⟨ha'.trans hw.1,hw.2.trans_lt hr⟩)
  have h₁ (u) (hw : u ∈ Icc t r) : B u ≤ 12*K*H b i := by
    have hu' : u ∈ Ico 0 (T b) := ⟨hT.trans hw.1,hw.2.trans_lt hr⟩
    have h₁ := (hz u hu').1 (by
      have he : T b-r = A*window b 40 i := sub_sub_cancel _ _
      linarith only [hw.2,he,hpos])
    linarith only [(hh _ hw).2.2.1,h₁]
  have hh' := hh _ (right_mem_Icc.mpr htr)
  have h₂ := excess_small htr (fun _ hw => (hh _ hw).1) h₁
    (fun _ hw => (hh _ hw).2.2.2.1) (fun _ hw => hL _ _ hT hw.1 (hw.2.trans_lt hr))
    (mul_pos (by positivity) (H_pos _ _)) (zero_le_one.trans hh'.2.2.2.2.1)
  have h₃ : (L b i)^39 ≤ H b i*s := by
    have h₃ := (hl i hi).trans hlow
    rw [window,show (39:ℝ)=((39:ℕ):ℝ) by norm_num,Real.rpow_natCast,
      div_le_iff₀ (H_pos _ _),mul_comm s] at h₃
    exact h₃
  have h₄ : r-t ≤ s := by unfold r t; linarith only [hpos]
  have h₅ : excessAt g f D r ≤ 2*gain c K*(L b i)^39 := hh'.2.2.2.2.2.1.trans hu
  have h₆ := (hh _ (left_mem_Icc.mpr htr)).2.2.2.2.2.2
  change R t ≤ _
  linarith only [h₆,h₂,h₅,mul_le_mul_of_nonneg_left h₃ (gain_pos hc hK).le,
    mul_le_mul_of_nonneg_left h₄ (mul_pos hK (H_pos b i)).le]

end GsqgSingular.Causal.Observed.Turn

end

/-!
# Orders of the product of the expanding and compressed lengths

All limits are taken on smooth times approaching the terminal time
from the left. In particular the orders concern a fixed initial pair
of vectors rather than a pair of time-dependent singular vectors.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.Causal.Observed.Turn

open MovingFrame FrameExistence Scales
open Shear (curl normalized model)

variable {b c C A K κ U D : ℝ} {g B Z f R : ℝ → ℝ}
  {M F : ℝ → Mat} {q : Point}

def Distortion (b : ℝ) (R : ℝ → ℝ) : Prop :=
  Filter.liminf (fun t => Real.log (R t)/clockLog (T b-t)) (𝓝[<] (T b)) = 117/5 ∧
  Filter.limsup (fun t => Real.log (R t)/Real.log (T b-t)⁻¹) (𝓝[<] (T b)) = 9/16

theorem distortion (hb : 0 < b) (hc : 0 < c) (hC : 0 < C) (hA : 0 < A)
    (hK : 0 < K) (hk : 0 < κ) (hU : 0 < U)
    (hL : LogIntervals b c C A g) (hW : LengthWindows b (c/2) (2*C) g)
    (hG : ∀ t r, 0 ≤ t → t ≤ r → r < T b → g t ≤ 2*g r)
    (hZ : ZIntervals b A κ K Z)
    (h : ∀ᶠ t in 𝓝[<] (T b), Late g B Z f R D t)
    (hpow : ∀ m : ℕ, ∀ᶠ t in 𝓝[<] (T b), R t^(m+1) ≤ g t)
    (hlow : ∀ᶠ t in 𝓝[<] (T b), 1 ≤ U*modulus (T b-t)*R t) : Distortion b R := by
  have hl := sample_low hb hc hA hK hL hW hZ h hpow
  have hh := sample_high hb hC hA hk hL hZ h
  obtain ⟨δ,hδ,hδ'⟩ := sample_between hb hc hA hK hG hZ h hl
  let W := fun r => R (T b-r)
  have hm : Tendsto (fun s => T b-s) (𝓝[>] (0:ℝ)) (𝓝[<] (T b)) := by
    rw [← remaining_map (T b)]
    rw [Tendsto,Filter.map_map,show ((fun s => T b-s) ∘ (fun s => T b-s)) = id by
      funext s; simp,Filter.map_id]
  have hp : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < W s := by
    filter_upwards [hm.eventually h] with s hs
    exact (zero_lt_one.trans_le hs.2.2.2.2.1).trans_le hs.2.2.2.2.2.1
  have hu : ∀ᶠ s in 𝓝[>] (0:ℝ), 1 ≤ U*modulus s*W s := by
    filter_upwards [hm.eventually hlow] with s hs
    rwa [sub_sub_cancel] at hs
  have hgain := gain_pos hc hK
  have hslow := slow_exact hb hA (show 0 < 2*gain c K by positivity) hU hp hu hl
  have hfast := fast_exact hb hA (show 0 < 96*K+16*gain c K by positivity) hδ
    (payoff_pos C hk) hp hδ' hh
  have h₁ : (fun t => Real.log (R t)/clockLog (T b-t)) = slowRatio W ∘ (fun t => T b-t) := by
    funext t
    simp only [slowRatio,W,Function.comp_apply,sub_sub_cancel]
  have h₂ : (fun t => Real.log (R t)/Real.log (T b-t)⁻¹) = orderRatio W ∘ (fun t => T b-t) := by
    funext t
    simp only [orderRatio,W,Function.comp_apply,sub_sub_cancel]
  rw [Distortion,h₁,h₂,liminf_comp,limsup_comp,remaining_map]
  exact ⟨hslow,hfast⟩

def product (F : ℝ → Mat) (D t : ℝ) :=
  FrameExistence.length (F t (1,0))*FrameExistence.length (F t (line D))

theorem compression_power (hf : Compression b F q D) (m : ℕ) :
    ∀ᶠ t in 𝓝[<] (T b), product F D t^(m+1) ≤ FrameExistence.length (F t (1,0)) := by
  filter_upwards [hf.2.2.2.2.1 m,Ioo_mem_nhdsLT (sub_lt_self (T b) (by norm_num : (0:ℝ)<1/32))]
    with t ht hs
  have h₁ : 32*(T b-t) ∈ Icc (0:ℝ) 1 := by
    constructor <;> linarith only [hs.1,hs.2]
  have h₂ := ht.trans (pow_le_one₀ h₁.1 h₁.2)
  unfold product
  rw [mul_pow,pow_succ (FrameExistence.length (F t (1,0)))]
  have h₃ := mul_le_mul_of_nonneg_right h₂
    (show 0 ≤ FrameExistence.length (F t (1,0)) from Real.sqrt_nonneg _)
  linarith only [h₃]

theorem shear_upper (M : Mat) {e q : Point} (he : dot e e = 1) (hq : dot q q = 1)
    (hz : 0 < curl M) (hm : ‖normalized M-model q‖ ≤ 1) :
    MovingFrame.shear M e ≤ 12*curl M := by
  have h₁ := norm_le_norm_sub_add (normalized M) (model q)
  have h₂ : ‖normalized M‖ ≤ 3 := by linarith only [hm,h₁,Shear.model_le hq]
  rw [normalized,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hz),
    ← div_eq_inv_mul,div_le_iff₀ hz] at h₂
  linarith only [h₂,(abs_le.mp (shear_size M he)).2]

theorem compression_late (hq : dot q q = 1) (hf : Compression b F q D)
    (hr : ∀ᶠ s in 𝓝[<] (T b), (F s).det = 1 ∧
      (∀ x, HasDerivAt (fun t => F t x) (M s (F s x)) s) ∧
      0 < curl (M s) ∧ ‖axis (F s (1,0)) - q‖ ≤ U*modulus (T b-s) ∧
      ‖normalized (M s) - model q‖ ≤ U*modulus (T b-s)) :
    ∀ᶠ t in 𝓝[<] (T b), Late
      (fun s => FrameExistence.length (F s (1,0)))
      (fun s => MovingFrame.shear (M s) (axis (F s (1,0))))
      (fun s => curl (M s)) (fun s => tilt (F s (1,0)) (F s (0,1)))
      (product F D) D t := by
  have hx : Tendsto (fun s => U*modulus (T b-s)) (𝓝[<] (T b)) (𝓝 0) := by
    simpa only [mul_zero] using (Shear.modulus_zero b).const_mul U
  filter_upwards [hr,hf.2.2.2.2.2,hx.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/40))]
    with t ht hs hu
  obtain ⟨hd,hd',hz,he,hm⟩ := ht
  have hw := (FlowJacobian.det_eq _).symm.trans hd
  have hp := wedge_ne hw
  have ha := axis_unit hp
  have h₁ := (aligned hz ha hq hu.le he hm).2
  have h₂ := shear_upper _ ha hq hz (hm.trans (hu.le.trans (by norm_num)))
  have h₃ := tilt_rate hw (hd' _) (hd' _)
  have h₄ : (FrameExistence.length (F t (1,0)))^2 = dot (F t (1,0)) (F t (1,0)) :=
    Real.sq_sqrt (FrameExistence.dot_pos hp).le
  refine ⟨length_pos hp,h₁,h₂,?_,?_⟩
  · rw [h₄,← tiltRate_eq hp]
    exact h₃
  simp only [excessAt,h₄]
  exact hs

theorem compression_distortion (hb : 0 < b) (hc : 0 < c) (hC : 0 < C)
    (hA : 0 < A) (hK : 0 < K) (hk : 0 < κ) (_hU : 0 < U) (hq : dot q q = 1)
    (hf : Compression b F q D)
    (hL : LogIntervals b c C A (fun t => FrameExistence.length (F t (1,0))))
    (hW : LengthWindows b (c/2) (2*C) (fun t => FrameExistence.length (F t (1,0))))
    (hG : Fast b M (fun t => FrameExistence.length (F t (1,0))))
    (hZ : ZIntervals b A κ K (fun t => curl (M t)))
    (hr : ∀ᶠ s in 𝓝[<] (T b), (F s).det = 1 ∧
      (∀ x, HasDerivAt (fun t => F t x) (M s (F s x)) s) ∧
      0 < curl (M s) ∧ ‖axis (F s (1,0)) - q‖ ≤ U*modulus (T b-s) ∧
      ‖normalized (M s) - model q‖ ≤ U*modulus (T b-s)) :
    Distortion b (product F D) := by
  obtain ⟨k,hk',hl⟩ := hf.2.2.2.1
  refine distortion (B := fun t => MovingFrame.shear (M t) (axis (F t (1,0))))
    (f := fun t => tilt (F t (1,0)) (F t (0,1))) (D := D)
    hb hc hC hA hK hk hk' hL hW hG.1 hZ ?_ (compression_power hf) (hl.mono fun _ ht => ht.1)
  exact compression_late hq hf hr

end GsqgSingular.Causal.Observed.Turn

end

/-!
# Direction, stretch, compression and the two orders of the product

The only differentiation at the origin uses the true flow before
the singular time. No spatial derivative of the terminal map is used.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.Causal.Observed.Turn

open MovingFrame Scales FrameChain TorusFlow SmoothStability

variable {α b c C τ c₀ : ℝ} {d : WaveBounds}

/-- The fixed compressed line is exactly the kernel of the limiting
rank one matrix. The normalization uses the first column length. -/
def DifferentialLimits (b : ℝ) (v : Velocity) (h : ∀ S, 0 < S → S < T b → Regular S v) : Prop :=
  ∃ (q : Point) (D : ℝ), dot q q = 1 ∧
    Tendsto (Shear.direction v h) (𝓝[<] (T b)) (𝓝 q) ∧
    Tendsto (fun t => Shear.normalized (fderiv ℝ (v t) 0)) (𝓝[<] (T b)) (𝓝 (Shear.model q)) ∧
    Tendsto (fun t => (length v h t)⁻¹ • flowMatrix v h t) (𝓝[<] (T b)) (𝓝 (rankOne q D)) ∧
    Tendsto (fun t => tilt (flowMatrix v h t (1,0)) (flowMatrix v h t (0,1))) (𝓝[<] (T b)) (𝓝 D) ∧
    Compression b (flowMatrix v h) q D ∧ Distortion b (product (flowMatrix v h) D)

theorem recovered_limits (hα : 1 < α) (hu : α < 2)
    (hd : d.good) (hc : 0 < c) (hC : 1 ≤ C)
    (hτ : 0 < τ) (hτ' : τ ≤ Stretch.window d.hi)
    (hc₀ : 0 < c₀) (hc₀' : c₀ ≤ 1) :
    ∀ᶠ b : ℝ in atTop, ∀ {X : ℕ → Type} [∀ n, TopologicalSpace (X n)] {E : ℕ → Type}
      {init : ∀ n, (X n → Wave) → E n → Prop}
      {step : ∀ n, ℕ → (X n → Stage b) → (X n → Wave) → E n → Prop}
      {N : ℕ → ℕ} {o : ∀ n, ℕ → Output (X n) (E n) b} {x : ∀ n, X n}
      {g : ℕ → Smooth} {θ : ℕ → Path} {u : ℕ → Velocity} {f : Smooth} {χ : Path} {v : Velocity},
      laws d α b c C τ c₀ → Tendsto N atTop atTop →
      (∀ n, chain (init n) (step n) d α c C τ c₀ (N n) (o n)) →
      (∀ n, Solves α (g n).val (T b) (θ n) (u n)) →
      Tendsto g atTop (𝓝 f) →
      (∀ n r, r ∈ Icc 0 (T b) → u n r 0 = 0) →
      (∀ n r, r ∈ Icc 0 (T b) → ((o n (N n)).y (x n)).M r = fderiv ℝ (u n r) 0) →
      ∀ (hm : Maximal α (center f.val) χ v) (hl : lifetime α (center f.val) = ENNReal.ofReal (T b)),
        let hv := Shear.regular_of_lifetime hm hl
        DifferentialLimits b v hv ∧ StretchOrders b (length v hv) ∧
          Shear.Terminal b (Shear.direction v hv) v ∧ StripLimit.PhysicalOrders (T b) v ∧
          Fast b (fun t => fderiv ℝ (v t) 0) (length v hv) := by
  have ha := zero_lt_one.trans hα
  have hτ₁ : τ ≤ 1 := hτ'.trans ((min_le_left _ _).trans (by norm_num))
  obtain ⟨K,κ,_,_,hsteps⟩ := steps hd hc hC ha hu hτ hτ' hc₀ hc₀'
  filter_upwards [hsteps,eventually_ge_atTop 42,
    Shear.increments hd hc hC ha hu hτ hτ' hc₀ hc₀',
    recovered_physical hα hu hd hc hC hτ hτ' hc₀ hc₀']
    with b hs hb hi hraw X inst E init step N o x g θ u f χ v hlaws hN ho h hg h₀ hM hm hl
  let hv := Shear.regular_of_lifetime hm hl
  let Y := fun n i => (o n i).y (x n)
  have hreg := Shear.remove_mean hm hl
  have hcol := length_tendsto (y := fun n => Y n (N n)) hα hu.le hreg hg h h₀ hM hv
  have hpos := zero_lt_one.trans_le hC
  have hsteps' := fun n => hs (ho n) (x n)
  have hadm (n i) (hij : i ≤ N n) : (Y n i).admissible c C τ i := ((ho n).2.1 i hij).2 (x n)
  have hw := stretch_windows (Y := Y) hb hc hpos hτ hN hsteps' hadm
    (fun n => half_steps hd hτ.le hτ₁ hc₀ hlaws (ho n) (x n))
    (fun t ht => (hcol t ht).1) (fun t ht => (hcol t ht).2)
  have hL : LogIntervals b c C τ (length v hv) := by
    intro i t r
    exact log_interval (Y := Y) hb hN hsteps' hadm
      (fun t ht => (hcol t ht).1) (fun t ht => (hcol t ht).2)
  have hgrad (t : ℝ) (ht : t ∈ Ico 0 (T b)) :
      Tendsto (fun n => (Y n (N n)).M t) atTop (𝓝 (fderiv ℝ (v t) 0)) :=
    (Shear.gradient_tendsto hα hu.le h hg hreg t ht).congr (fun n => (hM n _ ⟨ht.1,ht.2.le⟩).symm)
  have hZ := center_intervals (Y := Y) (Z := fun t => Shear.curl (fderiv ℝ (v t) 0))
    (by linarith) ha hc hpos hτ (half_pos (half_pos hd.1)) (Shear.bound_pos hd)
    hN (fun n => (ho n).growth_at hlaws (x n)) hadm (fun n => hi (ho n) (x n))
    (fun t ht => Shear.continuous_curl.continuousAt.tendsto.comp (hgrad t ht))
  obtain ⟨hr,hstretch,hdir,horder,hfast⟩ := hraw (x := x) hlaws hN ho h hg h₀ hM hm hl
  obtain ⟨q,D,hq,he,hgrad',hcol',htilt,hcompr⟩ := hr
  refine ⟨⟨q,D,hq,he,hgrad',hcol',htilt,hcompr,?_⟩,hstretch,hdir,horder,hfast⟩
  obtain ⟨q',_,he',_,_,U,_,hU,hr,_⟩ := hdir
  have heq : q' = q := tendsto_nhds_unique he' he
  subst q'
  have hz := velocity_fixed hα hu.le hreg hg h h₀
  refine compression_distortion (by linarith) hc hpos hτ
    (Shear.upper_pos α hpos (Shear.bound_pos hd))
    (Shear.factor_pos α (half_pos (half_pos hd.1)) C) hU hq hcompr hL hw hfast hZ ?_
  filter_upwards [hr,Ioo_mem_nhdsLT (T_pos b)] with t ht ht₀
  rw [direction_eq] at ht
  exact ⟨matrix_det hv hreg ⟨ht₀.1.le,ht₀.2⟩,matrix_derivative hα hu.le hv hreg hz ht₀,ht⟩

end GsqgSingular.Causal.Observed.Turn
