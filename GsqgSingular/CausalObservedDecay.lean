/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedPhysical

@[expose] public section

/-!
# Two different logarithmic scales for the excess of the compressed length

The scalar argument separates the estimates at the ends of the
stretch windows from those on the intervening intervals.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.Causal.Observed.Turn

open Scales

variable {b B C A K κ s : ℝ} {R : ℝ → ℝ}

def slowRatio (R : ℝ → ℝ) (s : ℝ) := Real.log (R s) / clockLog s

theorem clock_top : Tendsto clockLog (𝓝[>] (0:ℝ)) atTop := by
  have hx : Tendsto (fun t : ℝ => Real.log t⁻¹) (𝓝[>] (0:ℝ)) atTop := by
    refine tendsto_atTop.2 fun x => ?_
    filter_upwards [near_zero (Real.exp_pos (-x))] with t ht
    have h := Real.log_le_log ht.1 ht.2.le
    rw [Real.log_exp] at h
    rw [Real.log_inv]
    linarith
  exact Real.tendsto_sqrt_atTop.comp hx

theorem clock_scaled (hb : 0 < b) (hA : 0 < A) :
    Tendsto (fun i => clockLog (A*window b 40 i) / Real.log (L b i))
      atTop (𝓝 (5/3:ℝ)) := by
  have hl := tendsto_log_L hb
  have h₁ : Tendsto (fun i => 40 / Real.log (L b i)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hl
  have h₂ : Tendsto (fun i => (25/9*b^2+Real.log A) / (Real.log (L b i))^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp hl)
  have h₃ := (((tendsto_const_nhds (x := (25/9:ℝ))).sub h₁).sub h₂).sqrt
  have he : Real.sqrt (25/9:ℝ) = 5/3 := by
    rw [show (25/9:ℝ)=(5/3:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [sub_zero,sub_zero,he] at h₃
  refine h₃.congr fun i => ?_
  have hp := log_L_pos hb i
  have hdiv := Real.sqrt_div' (Real.log (A*window b 40 i)⁻¹) (sq_nonneg (Real.log (L b i)))
  rw [Real.sqrt_sq hp.le] at hdiv
  rw [clockLog,← hdiv]
  congr 1
  rw [Real.log_inv,Real.log_mul hA.ne' (window_pos _ _ _).ne',log_window,log_H]
  field_simp
  ring

theorem slow_sample (hb : 0 < b) (hA : 0 < A) (hC : 0 < C) :
    Tendsto (fun i => Real.log (C*(L b i)^39) / clockLog (A*window b 40 i))
      atTop (𝓝 exponent) := by
  have h₁ : Tendsto (fun i => Real.log C / Real.log (L b i)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_log_L hb)
  have h₂ := (h₁.add (tendsto_const_nhds (x := 39))).div (clock_scaled hb hA) (by norm_num)
  rw [show (0+39)/(5/3:ℝ) = exponent by norm_num [exponent]] at h₂
  refine h₂.congr fun i => ?_
  change (Real.log C / Real.log (L b i) + 39) / (clockLog (A*window b 40 i) / Real.log (L b i)) = _
  have hp := log_L_pos hb i
  rw [Real.log_mul hC.ne' (pow_ne_zero _ (L_pos _ _).ne'),Real.log_pow]
  push_cast
  field_simp

theorem slow_lower (hK : 0 < K)
    (hp : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < R s)
    (h : ∀ᶠ s in 𝓝[>] (0:ℝ), 1 ≤ K*modulus s*R s)
    {r : ℝ} (hr : r < exponent) : ∀ᶠ s in 𝓝[>] (0:ℝ), r ≤ slowRatio R s := by
  have hx := clock_top.const_mul_atTop (sub_pos.mpr hr)
  filter_upwards [hp,h,near_zero zero_lt_one,hx.eventually_ge_atTop (Real.log K)] with s hs hh ht hx
  have h₁ := Real.log_le_log zero_lt_one hh
  have hw : 0 < modulus s := Real.exp_pos _
  rw [Real.log_one,Real.log_mul (mul_pos hK hw).ne' hs.ne',
    Real.log_mul hK.ne' hw.ne',modulus,Real.log_exp] at h₁
  rw [slowRatio,le_div_iff₀ (clockLog_pos ht)]
  change Real.log K ≤ (exponent-r)*clockLog s at hx
  unfold clockLog at hx ⊢
  linarith only [hx,h₁]

theorem slow_exact (hb : 0 < b) (hA : 0 < A) (hC : 0 < C) (hK : 0 < K)
    (hp : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < R s)
    (h : ∀ᶠ s in 𝓝[>] (0:ℝ), 1 ≤ K*modulus s*R s)
    (hu : ∀ᶠ i in atTop, R (A*window b 40 i) ≤ C*(L b i)^39) :
    Filter.liminf (slowRatio R) (𝓝[>] (0:ℝ)) = exponent := by
  let S := {r : ℝ | ∀ᶠ s in 𝓝[>] (0:ℝ), r ≤ slowRatio R s}
  have h₁ : ∀ r < exponent, r ∈ S := fun _ hr => slow_lower hK hp h hr
  have h₂ : ∀ r ∈ S, r ≤ exponent := by
    intro r hr
    change ∀ᶠ s in 𝓝[>] (0:ℝ), r ≤ slowRatio R s at hr
    have hw := tendsto_scaled_window hb hA 40
    refine ge_of_tendsto (slow_sample hb hA hC) ?_
    filter_upwards [hu,hw.eventually hr,hw.eventually hp,hw.eventually (near_zero zero_lt_one)]
      with i hi hr' hpos hs
    exact hr'.trans (div_le_div_of_nonneg_right (Real.log_le_log hpos hi) (clockLog_pos hs).le)
  rw [liminf_eq]
  refine le_antisymm (csSup_le (show S.Nonempty from ⟨0,h₁ 0 exponent_pos⟩) h₂) ?_
  change exponent ≤ sSup S
  by_contra! hbad
  obtain ⟨r,h₃,h₄⟩ := exists_between hbad
  exact (not_lt_of_ge (le_csSup (show BddAbove S from ⟨exponent,h₂⟩) (h₁ r h₄))) h₃

theorem fast_sample (hb : 0 < b) (hA : 0 < A) (hC : 0 < C) (m : ℝ) :
    Tendsto (fun i => Real.log (C*H b (i+1)) / Real.log (A*window b m i)⁻¹)
      atTop (𝓝 (25/16:ℝ)) := by
  have h₁ : Tendsto (fun i => Real.log C / Real.log (H b i)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_log_H hb)
  have h₂ := (h₁.add (tendsto_log_H_ratio hb)).div (tendsto_log_window_ratio hb hA m) one_ne_zero
  rw [zero_add,div_one] at h₂
  refine h₂.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with i hi
  change (Real.log C / Real.log (H b i) + Real.log (H b (i+1)) / Real.log (H b i)) /
    (Real.log (A*window b m i)⁻¹ / Real.log (H b i)) = _
  rw [← add_div,div_div_div_cancel_right₀ (log_H_pos hb hi).ne',Real.log_mul hC.ne' (H_pos _ _).ne']

theorem log_inverse (hs : s ∈ Ioo (0:ℝ) 1) : 0 < Real.log s⁻¹ := by
  rw [Real.log_inv]
  exact neg_pos.mpr (Real.log_neg hs.1 hs.2)

theorem fast_upper (hb : 0 < b) (hA : 0 < A) (hC : 0 < C)
    (hp : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < R s)
    (hu : ∀ᶠ i in atTop, ∀ s ∈ Ioo 0 B, A*window b 40 i ≤ s → R s ≤ C*H b i*s)
    (hB : 0 < B) {r : ℝ} (hr : 9/16 < r) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), orderRatio R s ≤ r := by
  have hw := tendsto_scaled_window hb hA 40
  have hs := fast_sample hb hA hC 40
  have hr' : 25/16 < r+1 := by linarith only [hr]
  obtain ⟨n,hn⟩ := eventually_atTop.mp
    ((hs.eventually (gt_mem_nhds hr')).and (hw.eventually (near_zero zero_lt_one)) |>.and hu)
  filter_upwards [hp,near_zero hB,near_zero zero_lt_one,near_zero (mul_pos hA (window_pos b 40 n))]
    with s hpos ht hs' hx
  obtain ⟨i,hi,hl,hh⟩ := window_crossing (tendsto_nhdsWithin_iff.mp hw).1 hx.1 hx.2
  have h₁ := (hn i hi).1
  have h₂ := (hn (i+1) (hi.trans (Nat.le_succ _))).2 s ht hl
  have h₃ := (div_lt_iff₀ (log_inverse h₁.2)).mp h₁.1
  have h₄ := Real.log_le_log hpos h₂
  rw [Real.log_mul (mul_pos hC (H_pos _ _)).ne' ht.1.ne'] at h₄
  have h₅ := Real.log_le_log (inv_pos.mpr h₁.2.1) (inv_anti₀ ht.1 hh)
  have h₆ := mul_le_mul_of_nonneg_left h₅ (by linarith only [hr] : 0 ≤ r+1)
  rw [orderRatio,div_le_iff₀ (log_inverse hs')]
  linarith only [h₃,h₄,h₆,Real.log_inv s]

theorem fast_exact (hb : 0 < b) (hA : 0 < A) (hC : 0 < C) (hB : 0 < B) (hk : 0 < κ)
    (hp : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < R s)
    (hu : ∀ᶠ i in atTop, ∀ s ∈ Ioo 0 B, A*window b 40 i ≤ s → R s ≤ C*H b i*s)
    (hl : ∀ᶠ i in atTop, κ*H b (i+1)*window b 39 i ≤ R (window b 39 i)) :
    Filter.limsup (orderRatio R) (𝓝[>] (0:ℝ)) = 9/16 := by
  let S := {r : ℝ | ∀ᶠ s in 𝓝[>] (0:ℝ), orderRatio R s ≤ r}
  have h₁ : ∀ r > 9/16, r ∈ S := fun _ hr => fast_upper hb hA hC hp hu hB hr
  have h₂ : ∀ r ∈ S, 9/16 ≤ r := by
    intro r hr
    change ∀ᶠ s in 𝓝[>] (0:ℝ), orderRatio R s ≤ r at hr
    have hw := window_nbhd hb 39
    have hs := fast_sample hb zero_lt_one hk 39
    simp only [one_mul] at hs
    suffices h : (25/16:ℝ) ≤ r+1 by linarith
    refine le_of_tendsto hs ?_
    filter_upwards [hl,hw.eventually hr,hw.eventually (near_zero zero_lt_one)] with i hi hr' ht
    have h₃ := Real.log_le_log (mul_pos (mul_pos hk (H_pos _ _)) ht.1) hi
    rw [Real.log_mul (mul_pos hk (H_pos _ _)).ne' ht.1.ne'] at h₃
    rw [orderRatio,div_le_iff₀ (log_inverse ht)] at hr'
    rw [div_le_iff₀ (log_inverse ht)]
    linarith only [h₃,hr',Real.log_inv (window b 39 i)]
  rw [limsup_eq]
  refine le_antisymm ?_ (le_csInf (show S.Nonempty from ⟨1,h₁ 1 (by norm_num)⟩) h₂)
  change sInf S ≤ 9/16
  by_contra! hbad
  obtain ⟨r,h₃,h₄⟩ := exists_between hbad
  exact (not_lt_of_ge (csInf_le (show BddBelow S from ⟨9/16,h₂⟩) (h₁ r h₃))) h₄

end GsqgSingular.Causal.Observed.Turn

end

/-!
# Stretch between arbitrary times in a fixed wave window

On half of the final stretching interval the next rate is still
exponentially small. Shortening the interval in the admissibility
predicate yields this separation without changing the other constants.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.Causal.Observed.Turn

open MovingFrame Scales FrameChain LayerScale
open Shear (Increments curl)

variable {b α c C τ a D B K κ t r : ℝ} {i n : ℕ} {y : Stage b}
  {Y : ℕ → ℕ → Stage b} {N : ℕ → ℕ} {g Z : ℝ → ℝ}

theorem admissible_half (h : y.admissible c C τ i) (hτ : 0 < τ) :
    y.admissible c C (τ/2) i := by
  have hs : LaterStretch.interval (T b) (τ/2) (L b i) (H b i) ⊆
      LaterStretch.interval (T b) τ (L b i) (H b i) := by
    refine Icc_subset_Icc_left (sub_le_sub_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (half_le_self hτ.le) (by positivity)) (H_pos _ _).le) _)
  exact ⟨h.cont,h.trace,h.size,h.grow,h.ratio,fun s hs' => h.chi s (hs hs'),
    fun s hs' => h.shear s (hs hs'),fun s hs' => h.close s (hs hs'),
    h.regN.restrict hs,h.regb.restrict hs,h.final⟩

theorem interlace_half (hb : 0 < b) :
    ∀ᶠ i in atTop, window b 42 (i+1) ≤ window b 39 i/2 := by
  have h := (tendsto_rpow_div_Q hb 42).comp (tendsto_add_atTop_nat 1)
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with i hi
  have h₁ : L b (i+1) ^ (42:ℝ)/Q b (i+1) ≤ 1/2 := hi.le
  have h₂ := div_le_div_of_nonneg_right h₁ (H_pos b i).le
  rw [window,window,H_succ,← div_div]
  apply h₂.trans
  rw [div_right_comm]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (Real.one_le_rpow (one_lt_L hb i).le (by norm_num)) (H_pos _ _).le) (by norm_num)

theorem stage_interval (h : y.admissible c C τ i)
    (ht : 0 ≤ t) (htr : t ≤ r) (hr : r ≤ T b)
    (hw : T b-t ≤ τ*window b 40 i) :
    c/window b 39 i*(r-t) ≤ Real.log (y.F.g r)-Real.log (y.F.g t) ∧
    Real.log (y.F.g r)-Real.log (y.F.g t) ≤ C/window b 39 i*(r-t) := by
  let p := fun s => chi (y.M s) (y.F.e s)
  let f := fun s => Real.log (y.F.g s)
  have hs := Icc_subset_Icc ht hr
  have hd (s) (hh : s ∈ Icc t r) : HasDerivWithinAt f (p s) (Icc t r) s := by
    have hp := (y.F.positive _ (hs hh)).ne'
    refine (((y.F.dg _ (hs hh)).log hp).mono hs).congr_deriv ?_
    exact mul_div_cancel_right₀ _ hp
  have hsub : Icc t r ⊆ LaterStretch.interval (T b) τ (L b i) (H b i) := by
    rw [window,show (40:ℝ)=((40:ℕ):ℝ) by norm_num,Real.rpow_natCast,← mul_div_assoc] at hw
    exact Icc_subset_Icc (by linarith only [hw]) hr
  have hp (s) (hh : s ∈ Icc t r) : c/window b 39 i ≤ p s ∧ p s ≤ C/window b 39 i := by
    have h₁ := h.chi s (hsub hh)
    rw [window,show (39:ℝ)=((39:ℕ):ℝ) by norm_num,Real.rpow_natCast,
      div_div_eq_mul_div,div_div_eq_mul_div]
    simpa only [p,inv_pow,div_eq_mul_inv,mul_assoc] using h₁
  exact ⟨TimeChange.line_bound hd (fun s hh => (hp s hh).1)
    (left_mem_Icc.mpr htr) (right_mem_Icc.mpr htr) htr,by
      have h₁ := TimeChange.line_bound (fun s hh => (hd s hh).neg)
        (fun s hh => neg_le_neg (hp s hh).2) (left_mem_Icc.mpr htr) (right_mem_Icc.mpr htr) htr
      simp only [Pi.neg_apply,f] at h₁
      linarith only [h₁]⟩

theorem log_interval (hb : 42 ≤ b) (hN : Tendsto N atTop atTop)
    (h : ∀ n, Steps b K κ (N n) (Y n))
    (hm : ∀ n, ∀ i ≤ N n, (Y n i).admissible c C τ i)
    (hg : ∀ t ∈ Ico 0 (T b), Tendsto (fun n => (Y n (N n)).F.g t) atTop (𝓝 (g t)))
    (hp : ∀ t ∈ Ico 0 (T b), 0 < g t)
    (ht : 0 ≤ t) (htr : t ≤ r) (hr : r < T b)
    (hw : T b-t ≤ τ*window b 40 i) (hr' : window b 42 (i+1) ≤ T b-r) :
    c/window b 39 i*(r-t)-4 ≤ Real.log (g r)-Real.log (g t) ∧
    Real.log (g r)-Real.log (g t) ≤ C/window b 39 i*(r-t)+4 := by
  have ht' : t ∈ Ico 0 (T b) := ⟨ht,htr.trans_lt hr⟩
  have hr₀ : r ∈ Ico 0 (T b) := ⟨ht.trans htr,hr⟩
  have hh := ((hg _ hr₀).log (hp _ hr₀).ne').sub ((hg _ ht').log (hp _ ht').ne')
  have he : ∀ᶠ n in atTop, Real.log ((Y n (N n)).F.g r)-Real.log ((Y n (N n)).F.g t) ∈
      Icc (c/window b 39 i*(r-t)-4) (C/window b 39 i*(r-t)+4) := by
    filter_upwards [hN.eventually_ge_atTop i] with n hi
    have h₁ := stage_interval (hm n i hi) ht htr hr.le hw
    have h₂ := abs_le.mp ((h n).log_close hb ⟨ht,ht'.2.le⟩ hi (hr'.trans (sub_le_sub_left htr _)))
    have h₃ := abs_le.mp ((h n).log_close hb ⟨hr₀.1,hr.le⟩ hi hr')
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]
  exact isClosed_Icc.mem_of_tendsto hh he

def ZIntervals (b A κ K : ℝ) (Z : ℝ → ℝ) : Prop :=
  ∀ᶠ i in atTop, ∀ t ∈ Ico 0 (T b),
    (A*window b 40 i/2 ≤ T b-t → Z t ≤ K*H b i) ∧
    (T b-t ≤ window b 39 i → κ*H b (i+1) ≤ Z t)

theorem center_intervals (hb : 40 ≤ b)
    (hα : 0 < α) (hc : 0 < c) (hC : 0 < C) (hτ : 0 < τ)
    (ha : 0 < a) (hD : 0 < D) (hN : Tendsto N atTop atTop)
    (hg : ∀ n, Growth b c B (N n) (lengths (Y n)))
    (hm : ∀ n, ∀ i ≤ N n, (Y n i).admissible c C τ i)
    (hi : ∀ n, ∀ t ∈ Icc 0 (T b), Increments b α a D (N n) (Y n) t)
    (hz : ∀ t ∈ Ico 0 (T b), Tendsto (fun n => curl ((Y n (N n)).M t)) atTop (𝓝 (Z t))) :
    ZIntervals b τ (Shear.factor α a C) (Shear.upper b α c C D (τ/2)) Z := by
  have hb₀ : 0 < b := by linarith
  have hk := Shear.factor_pos α ha C
  obtain ⟨m,hm'⟩ := StripLimit.large_enough hb₀ hτ
  obtain ⟨l,hl⟩ := eventually_atTop.mp (((tendsto_H hb₀).const_mul_atTop hk).eventually_ge_atTop
    (2*C+2))
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop l] with i h₁ h₂ t ht
  have hs : T b-t ∈ Icc 0 (T b) := ⟨(sub_pos.mpr ht.2).le,sub_le_self _ ht.1⟩
  have ht₀ : t ∈ Icc 0 (T b) := ⟨ht.1,ht.2.le⟩
  constructor
  · intro hw
    refine le_of_tendsto (hz _ ht) (Eventually.of_forall fun n => ?_)
    have H₁ := hi n t ht₀
    rw [← sub_sub_cancel (T b) t] at H₁
    have H₂ := (H₁.off hb hα hc hC (half_pos hτ) hD (hg n)
      (fun j hj => admissible_half (hm n j hj) hτ) hs
      (show τ/2*window b 40 i ≤ T b-t by linarith only [hw])).2
    rwa [sub_sub_cancel] at H₂
  intro hw
  refine ge_of_tendsto (hz _ ht) ?_
  filter_upwards [hN.eventually_ge_atTop (i+1)] with n hn
  have H₁ := hi n t ht₀
  rw [← sub_sub_cancel (T b) t] at H₁
  have H₂ := H₁.on (by linarith) hα ha hC (hg n) (hm n) hs hn
    (hm' _ h₁) (hl _ (h₂.trans (Nat.le_succ _))) hw
  rwa [sub_sub_cancel] at H₂

end GsqgSingular.Causal.Observed.Turn

end

/-!
# Time comparison for the excess over reciprocal stretch
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.Causal.Observed.Turn

open Scales

variable {t r H k c d K T D : ℝ} {g B f : ℝ → ℝ}

/-- The scalar version of the lag. -/
def excessAt (g f : ℝ → ℝ) (D t : ℝ) := (g t)^2*(D-f t)

theorem excess_add (g f : ℝ → ℝ) (D t r : ℝ) (hr : 0 < g r) :
    excessAt g f D t = (g t)^2*(f r-f t) + (g t/g r)^2*excessAt g f D r := by
  unfold excessAt
  field_simp
  ring

theorem weighted_rate (f g B : ℝ → ℝ) {s t : ℝ} (hs : 0 < g s)
    (h : HasDerivAt f (B s/(g s)^2) s) :
    HasDerivAt (fun x => (g t)^2*f x) ((g t/g s)^2*B s) s := by
  refine (h.const_mul _).congr_deriv ?_
  field_simp

theorem excess_small (htr : t ≤ r) (hg : ∀ s ∈ Icc t r, 0 < g s)
    (hB : ∀ s ∈ Icc t r, B s ≤ H)
    (hd : ∀ s ∈ Icc t r, HasDerivAt f (B s/(g s)^2) s)
    (hG : ∀ s ∈ Icc t r, g t ≤ 2*g s)
    (hH : 0 < H) (hpos : 0 ≤ excessAt g f D r) :
    excessAt g f D t ≤ 4*H*(r-t) + 4*excessAt g f D r := by
  have h₁ (s) (hs : s ∈ Icc t r) : (g t/g s)^2 ≤ 4 :=
    (pow_le_pow_left₀ (div_nonneg (hg _ (left_mem_Icc.mpr htr)).le (hg _ hs).le)
      ((div_le_iff₀ (hg _ hs)).mpr (hG _ hs)) 2).trans_eq (by norm_num)
  have h₂ := TimeChange.line_bound
    (fun s hs => (weighted_rate f g B (t := t) (hg s hs) (hd s hs)).neg.hasDerivWithinAt)
    (fun s hs => neg_le_neg (mul_le_mul_of_nonneg_left (hB s hs) (sq_nonneg _)
      |>.trans (mul_le_mul_of_nonneg_right (h₁ s hs) hH.le)))
    (left_mem_Icc.mpr htr) (right_mem_Icc.mpr htr) htr
  simp only [Pi.neg_apply] at h₂
  rw [excess_add _ _ _ _ r (hg _ (right_mem_Icc.mpr htr))]
  exact add_le_add (by linarith only [h₂])
    (mul_le_mul_of_nonneg_right (h₁ _ (right_mem_Icc.mpr htr)) hpos)

theorem excess_large (htr : t ≤ r) (hg : ∀ s ∈ Icc t r, 0 < g s)
    (hB : ∀ s ∈ Icc t r, H ≤ B s)
    (hd : ∀ s ∈ Icc t r, HasDerivAt f (B s/(g s)^2) s)
    (hG : ∀ s ∈ Icc t r, Real.log (g s) - Real.log (g t) ≤ K)
    (hH : 0 < H) (hpos : 0 ≤ excessAt g f D r) :
    Real.exp (-K)^2*H*(r-t) ≤ excessAt g f D t := by
  have h₁ (s) (hs : s ∈ Icc t r) : Real.exp (-K) ≤ g t/g s := by
    have ht := hg _ (left_mem_Icc.mpr htr)
    rw [← Real.log_le_log_iff (Real.exp_pos _) (div_pos ht (hg _ hs)),
      Real.log_exp,Real.log_div ht.ne' (hg _ hs).ne']
    linarith only [hG s hs]
  have h₂ := TimeChange.line_bound
    (fun s hs => (weighted_rate f g B (t := t) (hg s hs) (hd s hs)).hasDerivWithinAt)
    (fun s hs => mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le (h₁ s hs) 2)
      (hB s hs) hH.le (sq_nonneg _))
    (left_mem_Icc.mpr htr) (right_mem_Icc.mpr htr) htr
  rw [excess_add _ _ _ _ r (hg _ (right_mem_Icc.mpr htr)),mul_sub ((g t)^2)]
  exact h₂.trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hpos))

theorem exponential_gain (htr : t ≤ r) (hg : ∀ s ∈ Icc t r, 0 < g s)
    (hB : ∀ s ∈ Icc t r, B s ≤ H)
    (hd : ∀ s ∈ Icc t r, HasDerivAt f (B s/(g s)^2) s)
    (hG : ∀ s ∈ Icc t r, k*(s-t)-4 ≤ Real.log (g s)-Real.log (g t))
    (hH : 0 < H) (hk : 0 < k) :
    (g t)^2*(f r-f t) ≤ Real.exp 8 * H / k := by
  let C := Real.exp 8 * H / k
  let P := fun s => Real.exp (-k*(s-t))
  let W := fun s => -(C*P s) - (g t)^2*f s
  have hp : 0 < C := by unfold C; positivity
  have hw (s) (hs : s ∈ Icc t r) : HasDerivWithinAt W
      (Real.exp 8 * H * P s - (g t/g s)^2*B s) (Icc t r) s := by
    have h₁ := (((hasDerivAt_id' s).sub_const t).const_mul (-k)).exp
    have h₂ := (h₁.const_mul C).neg.sub (weighted_rate f g B (t := t) (hg s hs) (hd s hs))
    refine h₂.hasDerivWithinAt.congr_deriv ?_
    unfold C P
    field_simp
  have hr (s) (hs : s ∈ Icc t r) :
      0 ≤ Real.exp 8 * H * P s - (g t/g s)^2 * B s := by
    have ht := hg _ (left_mem_Icc.mpr htr)
    have he : (g t/g s)^2 ≤ Real.exp 8 * P s := by
      unfold P
      rw [← Real.exp_add,← Real.log_le_log_iff (sq_pos_of_pos (div_pos ht (hg _ hs)))
        (Real.exp_pos _),Real.log_exp,Real.log_pow,Real.log_div ht.ne' (hg _ hs).ne']
      push_cast
      linarith only [hG s hs,mul_nonneg hk.le (sub_nonneg.mpr hs.1)]
    rw [mul_right_comm (Real.exp 8),sub_nonneg]
    exact (mul_le_mul_of_nonneg_left (hB _ hs) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right he hH.le)
  have h₁ := TimeChange.line_bound hw hr (left_mem_Icc.mpr htr) (right_mem_Icc.mpr htr) htr
  have h₂ : P t = 1 := by simp [P]
  unfold W at h₁
  rw [h₂] at h₁
  change _ ≤ C
  linarith only [h₁,mul_nonneg hp.le (show 0 ≤ P r from (Real.exp_pos _).le)]

theorem tail_le_one (m : ℕ) {u₀ u v : ℝ} (hp : 0 < u₀) (hu : 0 < u) (hv : 0 < v)
    (hpow : u₀^(m+1) ≤ v)
    (hlog : Real.log v + 2*((m:ℝ)+1)*(Real.log u-Real.log v) ≤ 0) :
    (u/v)^2*u₀ ≤ 1 := by
  have h₁ := Real.log_le_log (pow_pos hp (m+1)) hpow
  rw [Real.log_pow] at h₁
  push_cast at h₁
  rw [← Real.log_le_log_iff (by positivity) zero_lt_one,Real.log_one,
      Real.log_mul (by positivity) hp.ne',Real.log_pow,Real.log_div hu.ne' hv.ne']
  push_cast
  have hh : 0 < (m:ℝ)+1 := by positivity
  exact nonpos_of_mul_nonpos_right (by linarith only [hlog,h₁]) hh

end GsqgSingular.Causal.Observed.Turn
