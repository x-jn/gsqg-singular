/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedNormalize
public import GsqgSingular.CausalObservedTurnLower

@[expose] public section

/-!
# Lower bound along approximation-independent sample times

The angle of the measured column at the sample time differs from its
terminal value by a fixed multiple of the angular scale. The normalized
gradient has a smaller error relative to the column at the same time.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.Causal.Observed.Shear

open MovingFrame Scales FrameChain
open Turn (sample size modulus exponent)

variable {α b c C D a τ t K κ δ : ℝ} {n i : ℕ} {y : ℕ → Stage b}
  {Y : ℕ → ℕ → Stage b} {N : ℕ → ℕ} {M : ℝ → Mat} {w : ℝ → Point}

theorem size_ratio (hb : 0 < b) :
    Tendsto (fun i => size b (i+2) / size b (i+1)) atTop (𝓝 0) := by
  have h := ((tendsto_L_div_succ hb).comp (tendsto_add_atTop_nat 1)).pow 39
  rw [zero_pow (by norm_num : (39:ℕ) ≠ 0)] at h
  refine h.congr fun i => ?_
  change (L b (i+1) / L b (i+2))^39 = _
  rw [size,size,← div_pow,inv_div_inv]

theorem size_below (hb : 0 < b) (hK : 0 < K) (hδ : 0 < δ) :
    ∀ᶠ i in atTop, 2*K*size b (i+2) ≤ δ*size b (i+1) := by
  filter_upwards [(size_ratio hb).eventually (gt_mem_nhds
    (show 0 < δ/(2*K) by positivity))] with i h
  have hr : size b (i+2) / size b (i+1) < δ/(2*K) := h
  rw [div_lt_div_iff₀ (Turn.size_pos _ _) (by positivity)] at hr
  simpa only [mul_comm (2*K)] using hr.le

theorem aligned_sample (hb : 8 ≤ b) (hK : 0 < K) (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∀ {n : ℕ} {y : ℕ → Stage b}, i < n → Turn.Steps b K κ n y →
      Aligned b K δ n i y (sample b i) := by
  have hb₀ : 0 < b := by linarith
  filter_upwards [Turn.sample_mem hb₀,Turn.sample_cost hb₀ zero_lt_one (show 0 < 4*δ by positivity),
    size_below hb₀ hK hδ,(Turn.size_zero hb).eventually (gt_mem_nhds hδ)]
    with i ht hcost htail hsize n y hi hstep
  have hx : 8*((Q b (i+1))⁻¹)^480 ≤ δ*size b (i+1) := by
    linarith only [hcost,mul_nonneg (H_pos b i).le (window_pos b 42 (i+1)).le]
  have hs := Turn.size_pos b (i+1)
  constructor
  · rw [tiny_sq,sq]
    have hs' : size b (i+1) < δ := hsize
    exact mul_le_mul_of_nonneg_right hs'.le hs.le
  intro j hij hj
  rw [norm_sub_rev]
  rcases hij.eq_or_lt with hij | hij
  · subst j
    obtain ⟨he,_⟩ := (hstep.2 _ hi).2 _ ht (by
      rw [Turn.remaining,window,show L b (i+1)^(42:ℝ) = L b (i+1)^(42:ℕ) by
        simpa only [Nat.cast_ofNat] using Real.rpow_natCast (L b (i+1)) 42])
    have hh := dist_triangle ((y n).F.e (sample b i)) ((y (i+1)).F.e (sample b i))
      ((y i).F.e (sample b i))
    simp only [dist_eq_norm] at hh
    linarith only [hh,he,hx,htail,hstep.tail hK hb hi le_rfl ht,
      mul_nonneg hK.le (mul_nonneg hδ.le hs.le)]
  have hh := (hstep.tail hK hb hj.le le_rfl ht).trans
    ((mul_le_mul_of_nonneg_left (size_anti hb₀ (Nat.succ_le_succ hij))
      (show 0 ≤ 2*K by positivity)).trans htail)
  exact hh.trans (le_mul_of_one_le_left (by positivity) (by linarith))

theorem sample_angle (hb : 8 ≤ b)
    (hK : 0 < K) (hk : 0 < κ) (hC : 0 < C) (hN : Tendsto N atTop atTop)
    (hm : ∀ n, ∀ j ≤ N n, (Y n j).admissible c C τ j)
    (hstep : ∀ n, Turn.Steps b K κ (N n) (Y n))
    (hw : TendstoUniformlyOn (fun n => (Y n (N n)).F.e) w atTop (Icc 0 (T b))) :
    ∀ᶠ i in atTop, κ/2*size b (i+1) ≤ ‖w (sample b i)-w (T b)‖ := by
  have hb₀ : 0 < b := by linarith
  filter_upwards [Turn.sample_mem hb₀,Turn.sample_cost hb₀ hC hk,
    size_below hb₀ hK (show 0 < κ/4/2 by positivity)] with i ht hc hs
  refine ge_of_tendsto ((hw.tendsto_at ht).sub (hw.tendsto_at
    (right_mem_Icc.mpr (T_pos b).le))).norm ?_
  filter_upwards [hN.eventually_ge_atTop (i+1)] with n hi
  exact (hstep n).lower_bound hK hb hi (hm n i (Nat.le_of_succ_le hi)) ht hs hc

theorem sample_error (hb : 8 ≤ b)
    (hD : 0 < D) (hK : 0 < K) (ha : 0 < a) (hC : 0 < C)
    (hN : Tendsto N atTop atTop)
    (hm : ∀ n, ∀ j ≤ N n, (Y n j).admissible c C τ j)
    (hs : ∀ n, ∀ t ∈ Icc 0 (T b), Increments b α a D (N n) (Y n) t)
    (hM : ∀ t ∈ Ico 0 (T b), Tendsto (fun n => (Y n (N n)).M t) atTop (𝓝 (M t)))
    (hw : TendstoUniformlyOn (fun n => (Y n (N n)).F.e) w atTop (Icc 0 (T b)))
    (hstep : ∀ n, Turn.Steps b K κ (N n) (Y n))
    (hz : ∀ᶠ t in 𝓝[<] (T b), lower a C ≤ curl (M t)*(T b-t)) (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ‖normalized (M (sample b i))-model (w (sample b i))‖ ≤
      δ*size b (i+1) := by
  have hb₀ : 0 < b := by linarith
  have hR := ratio_pos hD hK ha hC
  have hL := loss_pos hD hK ha
  let ε := min 1 (δ/2/loss D K a)
  have hε : 0 < ε := by unfold ε; positivity
  have hε' : loss D K a*ε ≤ δ/2 := (le_div_iff₀' hL).mp (min_le_right _ _)
  filter_upwards [Turn.sample_mem hb₀,(Turn.sample_tendsto hb₀).eventually hz,
    aligned_sample (κ := κ) hb hK hε,Turn.sample_cost hb₀ hR (show 0 < 4*δ by positivity)]
    with i ht hzi he hc
  have ht' : sample b i ∈ Ico 0 (T b) := ⟨ht.1,sub_lt_self _ (window_pos _ _ _)⟩
  have hh := limit_compare (i := i) hb hD hK ha hC hN hm hs hM hw
    (show ε ∈ Icc (0:ℝ) 1 from ⟨hε.le,min_le_left _ _⟩) ht' hzi
    ((hN.eventually_ge_atTop (i+1)).mono fun n hn => he hn (hstep n))
  rw [Turn.remaining] at hh
  have hq := Q_pos b (i+1)
  linarith only [hh,hc,mul_le_mul_of_nonneg_right hε' (Turn.size_pos b (i+1)).le,
    show 0 ≤ ((Q b (i+1))⁻¹)^480 by positivity]

theorem lower_rate (hb : 8 ≤ b)
    (hD : 0 < D) (hK : 0 < K) (hk : 0 < κ) (ha : 0 < a) (hC : 0 < C)
    (hN : Tendsto N atTop atTop)
    (hm : ∀ n, ∀ j ≤ N n, (Y n j).admissible c C τ j)
    (hs : ∀ n, ∀ t ∈ Icc 0 (T b), Increments b α a D (N n) (Y n) t)
    (hM : ∀ t ∈ Ico 0 (T b), Tendsto (fun n => (Y n (N n)).M t) atTop (𝓝 (M t)))
    (hw : TendstoUniformlyOn (fun n => (Y n (N n)).F.e) w atTop (Icc 0 (T b)))
    (hstep : ∀ n, Turn.Steps b K κ (N n) (Y n))
    (hunit : ∀ t ∈ Icc 0 (T b), dot (w t) (w t) = 1)
    (hc : ContinuousOn w (Icc 0 (T b)))
    (hz : ∀ᶠ t in 𝓝[<] (T b), lower a C ≤ curl (M t)*(T b-t)) :
    ∀ᶠ i in atTop, κ/16/Real.exp (20*exponent)*modulus (T b-sample b i) ≤
      ‖normalized (M (sample b i))-model (w (T b))‖ := by
  have hb₀ : 0 < b := by linarith
  have hT : T b ∈ Icc 0 (T b) := right_mem_Icc.mpr (T_pos b).le
  have hlim := (hc _ hT).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨(tendsto_nhdsWithin_iff.mp (Turn.sample_tendsto hb₀)).1, Turn.sample_mem hb₀⟩)
  have hclose := Metric.tendsto_nhds.mp hlim (1/2) (by norm_num)
  filter_upwards [Turn.sample_modulus hb₀,Turn.sample_mem hb₀,hclose,
    sample_error hb hD hK ha hC hN hm hs hM hw hstep hz (show 0 < κ/16 by positivity),
    sample_angle hb hK hk hC hN hm hstep hw] with i hω ht he h₁ h₂
  have h₃ := model_lower (hunit _ hT) (hunit _ ht) (by rwa [← dist_eq_norm])
  have h₄ := dist_triangle (model (w (T b))) (normalized (M (sample b i)))
    (model (w (sample b i)))
  rw [dist_comm (model (w (T b))) (normalized (M (sample b i)))] at h₄
  simp only [dist_eq_norm] at h₄
  refine le_trans (b := κ/16*size b (i+1)) ?_ (by linarith only [h₁,h₂,h₃,h₄])
  refine (mul_le_mul_of_nonneg_left hω (by positivity : 0 ≤ κ/16/Real.exp (20*exponent))).trans_eq ?_
  rw [← mul_assoc,div_mul_cancel₀ _ (Real.exp_pos _).ne']

end GsqgSingular.Causal.Observed.Shear
