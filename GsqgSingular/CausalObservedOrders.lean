/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedStretch
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# The two limiting exponents of the horizontal stretch

The windows used for the lower and upper estimates are different.
Crossing each family separately gives the two sharp exponents.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.Causal.Observed.Turn

open Scales

variable {b c C s r : ℝ} {i : ℕ} {g : ℝ → ℝ}

def clockLog (s : ℝ) := Real.sqrt (Real.log s⁻¹)

def stretchRatio (b : ℝ) (g : ℝ → ℝ) (s : ℝ) :=
  Real.log (Real.log (g (T b-s))) / clockLog s

theorem clockLog_pos (hs : s ∈ Ioo (0:ℝ) 1) : 0 < clockLog s := by
  unfold clockLog
  rw [Real.log_inv]
  exact Real.sqrt_pos.2 (neg_pos.mpr (Real.log_neg hs.1 hs.2))

theorem clockLog_anti {t : ℝ} (hs : 0 < s) (ht : s ≤ t) : clockLog t ≤ clockLog s :=
  Real.sqrt_le_sqrt (Real.log_le_log (inv_pos.mpr (hs.trans_le ht)) (inv_anti₀ hs ht))

theorem clock_ratio (hb : 0 < b) (m : ℝ) :
    Tendsto (fun i => clockLog (window b m i) / Real.log (L b i))
      atTop (𝓝 (5/3:ℝ)) := by
  have hl := tendsto_log_L hb
  have h₁ : Tendsto (fun i => m / Real.log (L b i)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hl
  have h₂ : Tendsto (fun i => (25/9*b^2) / (Real.log (L b i))^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp hl)
  have h₃ := (((tendsto_const_nhds (x := (25/9:ℝ))).sub h₁).sub h₂).sqrt
  have he : Real.sqrt (25/9:ℝ) = 5/3 := by
    rw [show (25/9:ℝ)=(5/3:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [sub_zero,sub_zero,he] at h₃
  refine h₃.congr fun i => ?_
  have hp := log_L_pos hb i
  have hdiv := Real.sqrt_div' (Real.log (window b m i)⁻¹) (sq_nonneg (Real.log (L b i)))
  rw [Real.sqrt_sq hp.le] at hdiv
  rw [clockLog,← hdiv]
  congr 1
  rw [Real.log_inv,log_window,log_H]
  field_simp
  ring

theorem single_ratio (hb : 0 < b) (hc : 0 < c) (m : ℝ) :
    Tendsto (fun i => Real.log (c*L b i) / clockLog (window b m i)) atTop (𝓝 (3/5:ℝ)) := by
  have h₁ : Tendsto (fun i => Real.log c / Real.log (L b i)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_log_L hb)
  have h₂ := (h₁.add (tendsto_const_nhds (x := 1))).div (clock_ratio hb m) (by norm_num)
  rw [show (0+1)/(5/3:ℝ) = 3/5 by norm_num] at h₂
  refine h₂.congr fun i => ?_
  change (Real.log c / Real.log (L b i) + 1) / (clockLog (window b m i) / Real.log (L b i)) = _
  have hp := log_L_pos hb i
  rw [← div_self hp.ne',← add_div,div_div_div_cancel_right₀ hp.ne',Real.log_mul hc.ne' (L_pos _ _).ne']

theorem double_ratio (hb : 0 < b) (hc : 0 < c) (m : ℝ) :
    Tendsto (fun i => Real.log (c*L b i) / clockLog (window b m (i+1)))
      atTop (𝓝 (12/25:ℝ)) := by
  have h₁ : Tendsto (fun i => Real.log c / Real.log (L b (i+1))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_log_L hb).comp (tendsto_add_atTop_nat 1))
  have h₂ := (h₁.add (tendsto_const_nhds (x := 4/5))).div ((clock_ratio hb m).comp (tendsto_add_atTop_nat 1)) (by norm_num)
  rw [show (0+4/5)/(5/3:ℝ) = 12/25 by norm_num] at h₂
  refine h₂.congr fun i => ?_
  change (Real.log c / Real.log (L b (i+1)) + 4/5) /
    (clockLog (window b m (i+1)) / Real.log (L b (i+1))) = _
  have hp := log_L_pos hb (i+1)
  have he : Real.log (L b i) / Real.log (L b (i+1)) = 4/5 := by
    rw [div_eq_iff hp.ne',log_L_succ]
    ring
  rw [← he,← add_div,div_div_div_cancel_right₀ hp.ne',Real.log_mul hc.ne' (L_pos _ _).ne']

theorem near_zero (hs : 0 < s) : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo 0 s := Ioo_mem_nhdsGT hs

theorem LengthWindows.grows (h : LengthWindows b c C g) (hb : 0 < b) (hc : 0 < c) :
    Tendsto (fun s => Real.log (g (T b-s))) (𝓝[>] (0:ℝ)) atTop := by
  refine tendsto_atTop.2 fun x => ?_
  obtain ⟨i,hi,hx⟩ := (h.and (((tendsto_L hb).const_mul_atTop hc).eventually_ge_atTop x)).exists
  filter_upwards [near_zero (T_pos b),near_zero (window_pos b 39 i)] with s hs hw
  exact hx.trans ((hi _ ⟨hs.1,hs.2.le⟩).1 hw.2.le)

theorem LengthWindows.low (h : LengthWindows b c C g) (hb : 0 < b)
    (hc : 0 < c) (hr : r < 12/25) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), r ≤ stretchRatio b g s := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp
    (h.and (((double_ratio hb hc 39).eventually (lt_mem_nhds hr)).and
      (((tendsto_L hb).const_mul_atTop hc).eventually_ge_atTop 1)))
  filter_upwards [near_zero (window_pos b 39 m),near_zero (T_pos b),near_zero zero_lt_one]
    with s h₀ hs hs'
  obtain ⟨i,hi,h₁,h₂⟩ := window_crossing (tendsto_window hb 39) h₀.1 h₀.2
  obtain ⟨hw,hr',hp⟩ := hm i hi
  have hn : 1 ≤ c*L b i := hp
  have hpos := mul_pos hc (L_pos b i)
  have hlog := Real.log_le_log hpos ((hw s ⟨hs.1,hs.2.le⟩).1 h₂)
  have hu : r < Real.log (c*L b i)/clockLog (window b 39 (i+1)) := hr'
  exact hu.le.trans ((div_le_div_of_nonneg_left (Real.log_nonneg hn) (clockLog_pos hs')
    (clockLog_anti (window_pos _ _ _) h₁)).trans
      (div_le_div_of_nonneg_right hlog (clockLog_pos hs').le))

theorem LengthWindows.high (h : LengthWindows b c C g) (hb : 0 < b)
    (hc : 0 < c) (hC : 0 < C) (hr : 3/5 < r) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), stretchRatio b g s ≤ r := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp
    (h.and (((single_ratio hb hC 42).eventually (gt_mem_nhds hr)).and
      ((tendsto_scaled_window hb zero_lt_one 42).eventually (near_zero zero_lt_one))))
  filter_upwards [near_zero (window_pos b 42 m),near_zero (T_pos b),
    (h.grows hb hc).eventually_ge_atTop 1] with s h₀ hs hp
  obtain ⟨i,hi,h₁,h₂⟩ := window_crossing (tendsto_window hb 42) h₀.1 h₀.2
  obtain ⟨hw,hr',hpos⟩ := hm i hi
  rw [one_mul] at hpos
  have hn : 1 ≤ Real.log (g (T b-s)) := hp
  have hlog := Real.log_le_log (zero_lt_one.trans_le hn) ((hw s ⟨hs.1,hs.2.le⟩).2 h₁)
  have hu : Real.log (C*L b i)/clockLog (window b 42 i) < r := hr'
  exact ((div_le_div_of_nonneg_left (Real.log_nonneg hn) (clockLog_pos hpos)
    (clockLog_anti h₀.1 h₂)).trans
      (div_le_div_of_nonneg_right hlog (clockLog_pos hpos).le)).trans hu.le

theorem window_nbhd (hb : 0 < b) (m : ℝ) :
    Tendsto (window b m) atTop (𝓝[>] (0:ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_window hb m,Eventually.of_forall (window_pos _ _)⟩

theorem LengthWindows.liminf (h : LengthWindows b c C g) (hb : 0 < b)
    (hc : 0 < c) (hC : 0 < C) :
    Filter.liminf (stretchRatio b g) (𝓝[>] (0:ℝ)) = 12/25 := by
  let S := {r : ℝ | ∀ᶠ s in 𝓝[>] (0:ℝ), r ≤ stretchRatio b g s}
  have h₁ : ∀ r < 12/25, r ∈ S := fun _ hr => h.low hb hc hr
  have h₂ : ∀ r ∈ S, r ≤ 12/25 := by
    intro r hr
    change ∀ᶠ s in 𝓝[>] (0:ℝ), r ≤ stretchRatio b g s at hr
    have hw := (window_nbhd hb 42).comp (tendsto_add_atTop_nat 1)
    refine ge_of_tendsto (double_ratio hb hC 42) ?_
    filter_upwards [h,hw.eventually hr,hw.eventually (near_zero (T_pos b)),
      hw.eventually (near_zero zero_lt_one),hw.eventually ((h.grows hb hc).eventually_gt_atTop 0)]
      with i hi hr' ht hs hp
    have hu := (hi _ ⟨ht.1,ht.2.le⟩).2 le_rfl
    exact hr'.trans (div_le_div_of_nonneg_right (Real.log_le_log hp hu) (clockLog_pos hs).le)
  rw [liminf_eq]
  refine le_antisymm (csSup_le (show S.Nonempty from ⟨0,h₁ 0 (by norm_num)⟩) h₂) ?_
  change 12/25 ≤ sSup S
  by_contra! hbad
  obtain ⟨r,h₃,h₄⟩ := exists_between hbad
  exact (not_lt_of_ge (le_csSup (show BddAbove S from ⟨12/25,h₂⟩) (h₁ r h₄))) h₃

theorem LengthWindows.limsup (h : LengthWindows b c C g) (hb : 0 < b)
    (hc : 0 < c) (hC : 0 < C) :
    Filter.limsup (stretchRatio b g) (𝓝[>] (0:ℝ)) = 3/5 := by
  let S := {r : ℝ | ∀ᶠ s in 𝓝[>] (0:ℝ), stretchRatio b g s ≤ r}
  have h₁ : ∀ r > 3/5, r ∈ S := fun _ hr => h.high hb hc hC hr
  have h₂ : ∀ r ∈ S, 3/5 ≤ r := by
    intro r hr
    change ∀ᶠ s in 𝓝[>] (0:ℝ), stretchRatio b g s ≤ r at hr
    have hw := window_nbhd hb 39
    refine le_of_tendsto (single_ratio hb hc 39) ?_
    filter_upwards [h,hw.eventually hr,hw.eventually (near_zero (T_pos b)),
      hw.eventually (near_zero zero_lt_one)] with i hi hr' ht hs
    have hl := (hi _ ⟨ht.1,ht.2.le⟩).1 le_rfl
    exact (div_le_div_of_nonneg_right (Real.log_le_log (mul_pos hc (L_pos _ _)) hl)
      (clockLog_pos hs).le).trans hr'
  rw [limsup_eq]
  refine le_antisymm ?_ (le_csInf (show S.Nonempty from ⟨1,h₁ 1 (by norm_num)⟩) h₂)
  change sInf S ≤ 3/5
  by_contra! hbad
  obtain ⟨r,h₃,h₄⟩ := exists_between hbad
  exact (not_lt_of_ge (csInf_le (show BddBelow S from ⟨3/5,h₂⟩) (h₁ r h₃))) h₄

end GsqgSingular.Causal.Observed.Turn
