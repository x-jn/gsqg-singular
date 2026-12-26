/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedLimits

@[expose] public section

/-!
# Classification of the fixed tangent directions

There is only one compressed line. On every other line the image
length is asymptotic to a strictly positive multiple of the expansion.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.Causal.Observed.Turn

open MovingFrame FrameExistence Scales

variable {b D : ℝ} {F : ℝ → Mat} {q z : Point}

theorem image_kernel (hq : dot q q = 1) :
    rankOne q D z = 0 ↔ ∃ a : ℝ, z = a • line D := by
  constructor
  · intro h
    have hq' : q ≠ 0 := by intro h; simp [h,dot] at hq
    rw [rankOne_apply,smul_eq_zero] at h
    have h' := h.resolve_right hq'
    refine ⟨z.2,?_⟩
    ext <;> simp [line]
    linarith only [h']
  rintro ⟨a,rfl⟩
  rw [map_smul,line_kernel,smul_zero]

theorem log_compression {g h : ℝ → ℝ} {T : ℝ}
    (hg : Tendsto g (𝓝[<] T) atTop)
    (hh : Tendsto (fun t => g t*h t) (𝓝[<] T) atTop)
    (hu : ∀ m : ℕ, ∀ᶠ t in 𝓝[<] T, h t^(m+1)*g t^m ≤ (32*(T-t))^(m+1)) :
    Tendsto (fun t => Real.log (h t)/Real.log (g t)) (𝓝[<] T) (𝓝 (-1)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨m,hm⟩ := exists_nat_gt (1/ε)
  have hm' : 1 < ((m:ℝ)+1)*ε := by
    linarith only [(div_lt_iff₀ hε).mp hm,hε]
  filter_upwards [hg.eventually_gt_atTop 1,hh.eventually_gt_atTop 1,hu m,
    Ioo_mem_nhdsLT (sub_lt_self T (by norm_num : (0:ℝ)<1/32))] with t hg' hh' ht hs
  have h₁ := zero_lt_one.trans hg'
  have h₂ := pos_of_mul_pos_right (zero_lt_one.trans hh') h₁.le
  have h₃ := Real.log_pos hg'
  have h₄ := Real.log_pos hh'
  rw [Real.log_mul h₁.ne' h₂.ne'] at h₄
  have h₅ : 32*(T-t) ∈ Icc (0:ℝ) 1 := by constructor <;> linarith only [hs.1,hs.2]
  have h₆ := Real.log_le_log (mul_pos (pow_pos h₂ (m+1)) (pow_pos h₁ m))
    (ht.trans (pow_le_one₀ h₅.1 h₅.2))
  rw [Real.log_mul (pow_pos h₂ _).ne' (pow_pos h₁ _).ne',Real.log_pow,Real.log_pow,
    Real.log_one] at h₆
  push_cast at h₆
  rw [Real.dist_eq,abs_lt,lt_sub_iff_add_lt,lt_div_iff₀ h₃,sub_lt_iff_lt_add,div_lt_iff₀ h₃]
  constructor
  · linarith only [h₄,mul_pos hε h₃]
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (m:ℝ)+1)
  linarith only [h₆,mul_lt_mul_of_pos_right hm' h₃]

theorem Compression.log_ratio (h : Compression b F q D)
    (hg : Tendsto (fun t => FrameExistence.length (F t (1,0))) (𝓝[<] (T b)) atTop) :
    Tendsto (fun t => Real.log (FrameExistence.length (F t (line D))) /
      Real.log (FrameExistence.length (F t (1,0)))) (𝓝[<] (T b)) (𝓝 (-1)) :=
  log_compression hg h.2.1 h.2.2.2.2.1

theorem other_directions {g : ℝ → ℝ} {T : ℝ}
    (hg : Tendsto g (𝓝[<] T) atTop)
    (h : Tendsto (fun t => (g t)⁻¹ • F t) (𝓝[<] T) (𝓝 (rankOne q D)))
    (hq : dot q q = 1) (hz : ¬∃ a : ℝ, z = a • line D) :
    Tendsto (fun t => FrameExistence.length (F t z)/g t) (𝓝[<] T) (𝓝 |z.1+D*z.2|) ∧
    Tendsto (fun t => FrameExistence.length (F t z)) (𝓝[<] T) atTop := by
  have hp : 0 < |z.1+D*z.2| := by
    apply abs_pos.mpr
    intro h₀
    apply hz
    rw [← image_kernel hq,rankOne_apply,h₀,zero_smul]
  have hc : Continuous (fun M : Mat => FrameExistence.length (M z)) := by
    have hM : Continuous (fun M : Mat => M z) := continuous_id.clm_apply continuous_const
    unfold FrameExistence.length dot
    exact ((hM.fst.mul hM.fst).add (hM.snd.mul hM.snd)).sqrt
  have he : FrameExistence.length (rankOne q D z) = |z.1+D*z.2| := by
    rw [rankOne_apply]
    let a := z.1+D*z.2
    have h₁ : dot (a • q) (a • q) = a^2*dot q q := by
      simp only [dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
    rw [FrameExistence.length,h₁,hq,mul_one,Real.sqrt_sq_eq_abs]
  have h₁ : Tendsto (fun t => FrameExistence.length (F t z)/g t) (𝓝[<] T) (𝓝 |z.1+D*z.2|) := by
    rw [← he]
    refine (hc.continuousAt.tendsto.comp h).congr' ?_
    filter_upwards [hg.eventually_gt_atTop 0] with t ht
    change FrameExistence.length ((g t)⁻¹ • F t z) = _
    rw [length_smul (inv_pos.mpr ht),div_eq_inv_mul]
  refine ⟨h₁,tendsto_atTop.2 fun K => ?_⟩
  have h₂ := half_pos hp
  filter_upwards [h₁.eventually (lt_mem_nhds (half_lt_self hp)),hg.eventually_gt_atTop 0,
    (hg.const_mul_atTop h₂).eventually_ge_atTop K] with t ht h' h''
  exact h''.trans ((lt_div_iff₀ h').mp ht).le

end GsqgSingular.Causal.Observed.Turn

end

/-!
# Comparability on the shared sampling intervals

The older-stage length changes by a bounded factor. The next stage
still satisfies the prior bound in Growth. Every later stage is in
its early interval. Consequently the full length has bounded change.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.Causal.Observed.Turn

open Scales FrameChain LayerScale

variable {b c C A K κ U a D : ℝ} {g B Z f R : ℝ → ℝ}
  {Y : ℕ → ℕ → Stage b} {N : ℕ → ℕ}

def sampleEnd (b : ℝ) (i : ℕ) := T b - window b 42 (i+1)/2

def Prior (b C : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ᶠ i in atTop, ∀ t ∈ Icc (sample b i) (sampleEnd b i),
    Real.log (g t)-Real.log (g (sample b i)) ≤ C

theorem early_half (hb : 0 < b) (U : ℝ) :
    ∀ᶠ i in atTop, U*((L b (i+1))^41/H b (i+1)) ≤ window b 42 (i+1)/2 := by
  filter_upwards [((tendsto_L hb).comp (tendsto_add_atTop_nat 1)).eventually_ge_atTop
    (2*U)] with i hi
  have hh : 2*U ≤ L b (i+1) := hi
  have hh' := H_pos b (i+1)
  have hl := L_pos b (i+1)
  rw [window,show (42:ℝ)=((42:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    ← mul_div_assoc,div_right_comm _ (H b (i+1)) 2]
  apply div_le_div_of_nonneg_right _ hh'.le
  linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ L b (i+1)^41 by positivity)]

theorem sample_prior (hb : 42 ≤ b) (hC : 0 < C) (hA : 0 < A)
    (hN : Tendsto N atTop atTop)
    (h : ∀ n, Steps b K κ (N n) (Y n))
    (hG : ∀ n, Growth b c U (N n) (lengths (Y n)))
    (hm : ∀ n, ∀ i ≤ N n, (Y n i).admissible c C A i)
    (hg : ∀ t ∈ Ico 0 (T b), Tendsto (fun n => (Y n (N n)).F.g t) atTop (𝓝 (g t)))
    (hp : ∀ t ∈ Ico 0 (T b), 0 < g t) :
    Prior b (C+Real.log 2+4) g := by
  have hb₀ : 0 < b := by linarith
  obtain ⟨l,hl⟩ := StripLimit.large_enough hb₀ hA
  filter_upwards [eventually_ge_atTop l,early_half hb₀ U,interlace_half hb₀,
    (tendsto_add_atTop_nat 1).eventually (interlace_half hb₀),sample_mem hb₀]
    with i hi hu h₁ h₂ hs t ht
  have hw := window_pos b 42 (i+1)
  have hw' := window_pos b 39 i
  have ht' : window b 42 (i+1)/2 ≤ T b-t := by
    have h₀ : t ≤ T b-window b 42 (i+1)/2 := ht.2
    linarith only [h₀]
  have hs₀ : sample b i ∈ Ico 0 (T b) := ⟨hs.1,sub_lt_self _ hw⟩
  have ht₀ : t ∈ Ico 0 (T b) := ⟨hs.1.trans ht.1,by linarith only [ht',hw]⟩
  have ht₁ : t ∈ Icc 0 (T b) := ⟨ht₀.1,ht₀.2.le⟩
  have h₃ : window b 39 (i+1) ≤ window b 42 (i+1) :=
    div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (one_lt_L hb₀ _).le (by norm_num)) (H_pos _ _).le
  have h₄ : window b 42 (i+2) ≤ T b-t := h₂.trans ((div_le_div_of_nonneg_right h₃ (by norm_num : (0:ℝ) ≤ 2)).trans ht')
  refine le_of_tendsto (((hg _ ht₀).log (hp _ ht₀).ne').sub
    ((hg _ hs₀).log (hp _ hs₀).ne')) ?_
  filter_upwards [hN.eventually_ge_atTop (i+1)] with n hn
  have hex := (hG n).prior i hn t ht₁ (hu.trans ht')
  change (Y n (i+1)).F.g t ≤ 2*(Y n i).F.g t at hex
  have h₅ := Real.log_le_log ((Y n (i+1)).F.positive t ht₁) hex
  rw [Real.log_mul two_ne_zero ((Y n i).F.positive _ ht₁).ne'] at h₅
  have h₆ := (stage_interval (hm n i (Nat.le_of_succ_le hn)) hs.1 ht.1 ht₀.2.le
    (show T b-sample b i ≤ A*window b 40 i by
      rw [remaining]
      linarith only [h₁,hw,hl i hi])).2
  have h₇ := (h n).log_close hb hs (Nat.le_of_succ_le hn) (remaining _ _).ge
  have h₈ := (h n).log_close hb ht₁ hn h₄
  have h₉ : C/window b 39 i*(t-sample b i) ≤ C := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hw']
    apply mul_le_mul_of_nonneg_left _ hC.le
    linarith only [h₁,ht',hw,remaining b i]
  linarith only [h₅,h₆,(abs_le.mp h₇).1,(abs_le.mp h₈).2,h₉]

theorem sample_lag (hb : 0 < b) (hk : 0 < κ) (hG : Prior b C g)
    (hZ : ZIntervals b A κ K Z)
    (h : ∀ᶠ t in 𝓝[<] (T b), Late g B Z f R D t) :
    ∀ᶠ i in atTop, Real.exp (-C)^2*κ/4 * (L b (i+1))^42 ≤ excessAt g f D (sample b i) := by
  filter_upwards [hG,hZ,interlace_half hb,(sample_tendsto hb).eventually (tail_event h),sample_mem hb]
    with i hg hz hi hp ht
  have hpos := window_pos b 42 (i+1)
  have htr : sample b i ≤ sampleEnd b i := sub_le_sub_left (half_le_self hpos.le) _
  have hr : sampleEnd b i < T b := sub_lt_self _ (half_pos hpos)
  have hh (s) (hs : s ∈ Icc (sample b i) (sampleEnd b i)) :
      Late g B Z f R D s := hp s ⟨hs.1,hs.2.trans_lt hr⟩
  have h₁ (s) (hs : s ∈ Icc (sample b i) (sampleEnd b i)) : κ*H b (i+1)/2 ≤ B s := by
    have hs' : s ∈ Ico 0 (T b) := ⟨ht.1.trans hs.1,hs.2.trans_lt hr⟩
    have h₁ := (hz s hs').2 (by linarith only [hs.1,remaining b i,hi,hpos])
    linarith only [(hh _ hs).2.1,h₁]
  have h₃ := excess_large htr (fun _ hs => (hh _ hs).1) h₁
    (fun _ hs => (hh _ hs).2.2.2.1) hg (half_pos (mul_pos hk (H_pos _ _)))
    (zero_le_one.trans (hh _ (right_mem_Icc.mpr htr)).2.2.2.2.1)
  refine le_trans ?_ h₃
  rw [show sampleEnd b i-sample b i = window b 42 (i+1)/2 by unfold sampleEnd sample; ring,
    window,show (42:ℝ)=((42:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have hH := H_pos b (i+1)
  apply le_of_eq
  field_simp
  ring

end GsqgSingular.Causal.Observed.Turn

end

/-!
# Sharp angular deviations at the same sample times
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.Causal.Observed.Turn

open MovingFrame Scales FrameExistence

variable {b c C A K κ U a D : ℝ} {g B Z f R : ℝ → ℝ} {F : ℝ → Mat} {q : Point}

/-- A common sample sequence for all the angular observables. -/
def Sharp (b : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ l u : ℝ, 0 < l ∧ 0 < u ∧
    (∀ᶠ t in 𝓝[<] (T b), f t ≤ u*modulus (T b-t)) ∧
    ∀ᶠ i in atTop, l*modulus (T b-sample b i) ≤ f (sample b i)

theorem sample_modulus_lower (hb : 0 < b) (i : ℕ) :
    size b (i+1) ≤ modulus (T b-sample b i) := by
  let x := Real.log (L b (i+1))
  have hx : 0 < x := log_L_pos hb _
  let y := Real.log (window b 42 (i+1))⁻¹
  have hy : y = (25/9)*(x^2-b^2)-42*x := by
    unfold y x
    rw [Real.log_inv,log_window,log_H]
    ring
  have he : Real.sqrt y ≤ 5/3*x := Real.sqrt_le_iff.mpr ⟨by positivity,
    by linarith only [hy,sq_nonneg b,hx]⟩
  rw [remaining,modulus,size,inv_pow,← Real.exp_log (pow_pos (L_pos _ _) _),
    ← Real.exp_neg,Real.exp_le_exp,Real.log_pow]
  change -(↑(39:ℕ)*x) ≤ -exponent*Real.sqrt y
  unfold exponent
  push_cast
  linarith only [he]

theorem sample_negligible (hb : 0 < b) (hK : 0 < K) (ha : 0 < a) :
    ∀ᶠ i in atTop, 2/(K*L b (i+1)^42) ≤ a*modulus (T b-sample b i) := by
  filter_upwards [((tendsto_L hb).comp (tendsto_add_atTop_nat 1)).eventually_ge_atTop
    (2/(a*K))] with i hi
  have hL := L_pos b (i+1)
  have h₃ : 2/(a*K) ≤ L b (i+1)^3 :=
    le_trans hi (le_self_pow₀ (one_lt_L hb _).le (by norm_num))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sample_modulus_lower hb i) ha.le)
  rw [size,inv_pow,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ (mul_pos ha hK)).mp h₃)
    (pow_pos hL 39).le]

theorem time_negligible (b : ℝ) (ha : 0 < a) :
    ∀ᶠ t in 𝓝[<] (T b), T b-t ≤ a*modulus (T b-t) := by
  have h := clock_top.comp (show Tendsto (fun t => T b-t) (𝓝[<] (T b)) (𝓝[>] (0:ℝ))
    from (remaining_map _).le)
  filter_upwards [h.eventually_ge_atTop (exponent+1),h.eventually_ge_atTop (-Real.log a),
    Ioo_mem_nhdsLT (sub_lt_self (T b) zero_lt_one)] with t h₁ h₂ ht
  let x := clockLog (T b-t)
  have h₁ : exponent+1 ≤ x := h₁
  have h₂ : -Real.log a ≤ x := h₂
  have hs : T b-t ∈ Ioo (0:ℝ) 1 :=
    ⟨sub_pos.mpr ht.2,by linarith only [ht.1]⟩
  have he : x^2 = -Real.log (T b-t) :=
    (Real.sq_sqrt (log_inverse hs).le).trans (Real.log_inv _)
  have hw : 0 < modulus (T b-t) := Real.exp_pos _
  rw [← Real.log_le_log_iff hs.1 (mul_pos ha hw),Real.log_mul ha.ne' hw.ne',modulus,Real.log_exp]
  change Real.log (T b-t) ≤ Real.log a + -exponent*x
  have hx : 0 < x := clockLog_pos hs
  linarith only [mul_le_mul_of_nonneg_right h₁ hx.le,h₂,he]

theorem sharp_transfer {e d f : ℝ → ℝ} {u v w : ℝ}
    (hb : 0 < b) (h : Sharp b d) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (he : ∀ ε > 0, ∀ᶠ t in 𝓝[<] (T b), e t ≤ ε*modulus (T b-t))
    (hf : ∀ t, u*d t ≤ f t + w*e t ∧ f t ≤ v*d t + w*e t) :
    Sharp b f := by
  obtain ⟨l,U,hl,hU,h₁,h₂⟩ := h
  refine ⟨u*l/2,v*U+w,by positivity,by positivity,?_,?_⟩
  · filter_upwards [he 1 zero_lt_one,h₁] with t ht hs
    linarith only [(hf t).2,mul_le_mul_of_nonneg_left hs hv.le,mul_le_mul_of_nonneg_left ht hw.le]
  let ε := u*l/2/w
  have hε : 0 < ε := by unfold ε; positivity
  filter_upwards [h₂,(sample_tendsto hb).eventually (he ε hε)] with i hi ht
  have h₃ := mul_le_mul_of_nonneg_left ht hw.le
  unfold ε at h₃
  rw [← mul_assoc,mul_div_cancel₀ _ hw.ne'] at h₃
  linarith only [h₃,(hf (sample b i)).1,mul_le_mul_of_nonneg_left hi hu.le]

theorem sharp_line (hb : 0 < b) (hK : 0 < K)
    (h : Sharp b (fun t => ‖axis (F t (1,0))-q‖))
    (hc : Compression b F q D)
    (hd : ∀ᶠ t in 𝓝[<] (T b), (F t).det = 1)
    (hl : ∀ᶠ i in atTop, K*L b (i+1)^42 ≤ lag
      (F (sample b i) (1,0)) (F (sample b i) (0,1)) D) :
    Sharp b (fun t => ‖axis (F t (line D))+q‖) := by
  obtain ⟨l,_,hl₀,_,_,hlo⟩ := h
  obtain ⟨u,hu,hhi⟩ := hc.2.2.2.1
  refine ⟨l/2,u,half_pos hl₀,hu,hhi.mono fun _ h => h.2,?_⟩
  have ht := sample_tendsto hb
  filter_upwards [hlo,hl,sample_negligible hb hK (half_pos hl₀),
    ht.eventually hd,ht.eventually hc.2.2.2.2.2] with i hi hl he hd hlag
  let p := axis (F (sample b i) (1,0))
  let r := axis (F (sample b i) (line D))
  have h₁ : ‖r+p‖ ≤ l/2*modulus (T b-sample b i) :=
    (line_estimate hd hlag.1).2.2.trans ((div_le_div_of_nonneg_left
      (by norm_num) (mul_pos hK (pow_pos (L_pos _ _) _)) hl).trans he)
  have h₂ : ‖p-q‖ ≤ ‖r+p‖ + ‖r+q‖ := by
    rw [show p-q = (r+p)-(r+q) by abel]
    exact norm_sub_le _ _
  change l*modulus (T b-sample b i) ≤ ‖p-q‖ at hi
  change _ ≤ ‖r+q‖
  linarith only [h₁,h₂,hi]

end GsqgSingular.Causal.Observed.Turn
