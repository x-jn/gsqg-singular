/- Jianuo Xu, 2026. CC BY 4.0. The comparison of the first wave with
   its terminal size adapts Gsqg/FirstMatrix.lean in x-jn/gsqg-blowup,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. -/
module

public import GsqgSingular.FrameChain
public import GsqgSingular.Velocity

@[expose] public section

/-!
# Initializing the stretching construction with the first matrix

The variable t denotes physical time. The input errors on the diagonal
and the upper right are of order r₀. Only the lower left requires a
first-order expansion with an error small compared with r₀. The scale
threshold is chosen before the graph and the trial data.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Real Set Filter MovingFrame FirstStretch FrameChain
open Stretch (entries)
open scoped Topology

variable {L t f hi α b τ D : ℝ} {A : ℝ → Mat} {d : WaveBounds}

/-- The derivative of the actual Fourier velocity at the origin. The
scalar entering this definition already includes its amplitude. -/
def centerMatrix (α : ℝ) (F : Path) (t : ℝ) : Mat :=
  fderiv ℝ (Synthesis.velocity α (F t)) 0

theorem center_trace (ha : α ≤ 2) {F : Path} (h : SmoothPeriodic (F t)) :
    traceless (centerMatrix α F t) := by
  have hc := Synthesis.velocity_smooth ha h
  have hd := (hc.differentiable (by simp) (0 : Point)).hasFDerivAt
  have he := congrFun (FourierDeriv.divergence_free (hc.of_le (by simp))
    (Synthesis.velocity_periodic _ _) (Synthesis.velocity_law ha h)) 0
  unfold FourierDeriv.divergence at he
  rw [hd.fst.fderiv,hd.snd.fderiv] at he
  exact he

def wave (f : ℝ) (A : ℝ → Mat) : Wave := ⟨f,A,0⟩

theorem wave_range (hL : 0 < L) (hf : 0 < f) (hhi : f ≤ hi) (ht : t ∈ full L) :
    waveAt L f t ∈ Icc (exp (-hi) * FirstStretch.freq L) (FirstStretch.freq L) := by
  have hl : -(time L) ≤ t-time L := by linarith [ht.1]
  have hu : t-time L ≤ 0 := sub_nonpos.mpr ht.2
  have hm := Stretch.wave_mono (inv_pos.mpr hL) hf
  refine ⟨le_trans ?_ (hm hl), (hm hu).trans_eq ?_⟩
  · rw [Stretch.wave,time,show f * L⁻¹ ^ 40 * -(L^40) = -f by field_simp]
    rw [mul_comm (exp _)]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hhi)) (by unfold FirstStretch.freq; positivity)
  · simp [Stretch.wave,FirstStretch.freq]

theorem wave_start (hL : 0 < L) (f : ℝ) :
    waveAt L f 0 = exp (-f) * FirstStretch.freq L := by
  rw [waveAt,Stretch.wave,time,zero_sub,show f * L⁻¹ ^ 40 * -(L^40) = -f by field_simp]
  exact mul_comm _ _

theorem wave_end (L f : ℝ) : waveAt L f (time L) = FirstStretch.freq L := by
  simp [waveAt,Stretch.wave,FirstStretch.freq]

theorem freq_pos (hL : 0 < L) : 0 < FirstStretch.freq L := by
  unfold FirstStretch.freq
  positivity

def noise (L : ℝ) := (L⁻¹)^75 * FirstStretch.freq L

theorem noise_bounds (hL : 1 ≤ L) :
    0 < noise L ∧ noise L ≤ FirstStretch.freq L ∧
    FirstStretch.freq L ^ 2 ≤ noise L := by
  have hp := zero_lt_one.trans_le hL
  have hf := freq_pos hp
  have hu := inv_le_one_of_one_le₀ hL
  unfold noise
  refine ⟨by positivity,mul_le_of_le_one_left hf.le (pow_le_one₀ (by positivity) hu),?_⟩
  rw [sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity) hu
    (by norm_num : (75:ℕ) ≤ 78)) hf.le

theorem freq_limit : Tendsto FirstStretch.freq atTop (𝓝 0) := by
  change Tendsto (fun x : ℝ => x⁻¹ ^ 78) atTop (𝓝 0)
  simpa only [zero_pow (by norm_num : (78:ℕ) ≠ 0)] using
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 78

theorem noise_limit (D : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, D * noise L ≤ c * FirstStretch.freq L := by
  have he : Tendsto (fun L : ℝ => D * (L⁻¹)^75) atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : (75:ℕ) ≠ 0),mul_zero] using
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 75).const_mul D
  filter_upwards [eventually_gt_atTop (0 : ℝ), he.eventually (ge_mem_nhds hc)] with L hL hl
  rw [noise,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hl (freq_pos hL).le

theorem zero_box {a : ℝ} (ha : 0 ≤ a) : FirstStretch.Box 0 a := by
  constructor <;> simpa [entries] using ha

theorem box_norm {M : Mat} {a : ℝ} (h : ‖M‖ ≤ a) : FirstStretch.Box M a := by
  have h₁ : ‖M (1,0)‖ ≤ a := by
    simpa [Prod.norm_def] using
      (M.le_opNorm (1,0)).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have h₂ : ‖M (0,1)‖ ≤ a := by
    simpa [Prod.norm_def] using
      (M.le_opNorm (0,1)).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  exact ⟨(norm_fst_le _).trans h₁,(norm_fst_le _).trans h₂,
    (norm_snd_le _).trans h₁,(norm_snd_le _).trans h₂⟩

/-- A Lipschitz bound on the complete time interval suffices for every
choice of the shorter window parameter τ. -/
theorem of_entries (hL : 0 < L) {c C : ℝ} (hC : 0 ≤ C)
    (htr : ∀ t ∈ full L, traceless (A t))
    (hb : ∀ t ∈ full L, c ≤ (entries (A t)).b ∧ (entries (A t)).b ≤ C)
    (ha : ∀ t ∈ full L, |(entries (A t)).a| ≤ C*waveAt L f t)
    (hc : ∀ t ∈ full L, c*waveAt L f t ≤ (entries (A t)).c ∧
      (entries (A t)).c ≤ C*waveAt L f t)
    (hl : ∀ t ∈ full L, ∀ u ∈ full L,
      ‖A t - A u‖ ≤ C*FirstStretch.freq L*|t-u|) (τ : ℝ) :
    FirstStretch.Data c C f τ L A 0 := by
  have hd := mul_nonneg hC (freq_pos hL).le
  have hbox t ht u hu := box_norm (hl t ht u hu)
  have hreg := FirstStretch.Regular.of_bound hd hl
  obtain ⟨_,hcont⟩ := hreg.1
  have hε : 0 ≤ (L⁻¹)^400 := by positivity
  refine ⟨hcont.continuousOn,continuousOn_const,htr,fun _ _ => by simp [traceless],hb,
    fun t ht => (ha t ht).trans (le_add_of_nonneg_right hε),?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun t ht => ⟨(sub_le_self _ hε).trans (hc t ht).1,
      (hc t ht).2.trans (le_add_of_nonneg_right hε)⟩
  · exact fun _ _ => zero_box (by unfold error; positivity)
  · exact (FirstStretch.Regular.of_bound (f := fun t => (entries (A t)).a) hd
      (a := 0) (b := time L) (fun t ht u hu => (hbox t ht u hu).a)).restrict inter_subset_right
  · exact (FirstStretch.Regular.of_bound (f := fun t => (entries (A t)).b) hd
      (a := 0) (b := time L) (fun t ht u hu => (hbox t ht u hu).b)).restrict inter_subset_right
  · exact (FirstStretch.Regular.of_bound (f := fun t => (entries (A t)).c) hd
      (a := 0) (b := time L) (fun t ht u hu => (hbox t ht u hu).c)).restrict inter_subset_right
  · exact (FirstStretch.Regular.of_bound (f := fun t => (entries (A t)).d) hd
      (a := 0) (b := time L) (fun t ht u hu => (hbox t ht u hu).d)).restrict inter_subset_right
  · intro t _ u _
    simp only [Pi.zero_apply,sub_zero]
    exact zero_box (by positivity)

/-- Direct entry estimates in the first-strip normalization. -/
theorem wave_first (hd : d.good) (hD : 0 ≤ D) (hDu : D * exp d.hi ≤ d.upper) :
    ∀ᶠ b : ℝ in atTop, ∀ f ∈ Icc d.lo d.hi, ∀ A : ℝ → Mat,
      let L := Scales.L b 0
      (∀ t ∈ full L, traceless (A t)) →
      (∀ t ∈ full L, |(entries (A t)).a| ≤ D*FirstStretch.freq L) →
      (∀ t ∈ full L, ∃ β ∈ Icc (2*d.lower) (d.upper-d.lower),
        |(entries (A t)).b - β| ≤ D*FirstStretch.freq L) →
      (∀ t ∈ full L, ∃ β ∈ Icc (2*d.lower) (d.upper-d.lower),
        |(entries (A t)).c - β*waveAt L f t| ≤ D*(noise L + FirstStretch.freq L ^ 2)) →
      (∀ t ∈ full L, ∀ u ∈ full L, ‖A t - A u‖ ≤ D*FirstStretch.freq L*|t-u|) →
      ∀ τ, (wave f A).first d b τ := by
  obtain ⟨hc,hC,hlo,hhi,_⟩ := hd
  have hp := hlo.trans_le hhi
  have hDC : D ≤ d.upper := (le_mul_of_one_le_right hD (one_le_exp_iff.mpr hp.le)).trans hDu
  have hL : Tendsto (fun b => Scales.L b 0) atTop atTop := by
    simpa only [Scales.L_zero] using (tendsto_exp_atTop : Tendsto exp atTop atTop)
  have he := (freq_limit.const_mul D).eventually
    (ge_mem_nhds (show D*0 < d.lower by rw [mul_zero]; exact hc))
  filter_upwards [hL.eventually (eventually_ge_atTop 1),hL.eventually he,
    hL.eventually (noise_limit (2*D) (mul_pos hc (exp_pos (-d.hi))))] with b hl h₀ h₁
  intro f hf A L ht ha hb hq hLip τ
  have hpos : 0 < L := zero_lt_one.trans_le hl
  have hr t (ht : t ∈ full L) := wave_range hpos (hlo.trans_le hf.1) hf.2 ht
  have hF := freq_pos hpos
  refine ⟨hf,of_entries (f := f) hpos hC.le ht ?_ ?_ ?_ ?_ τ⟩
  · intro t hv
    obtain ⟨β,hβ,hm⟩ := hb t hv
    obtain ⟨hx,hy⟩ := abs_le.mp (hm.trans h₀)
    constructor <;> linarith only [hx,hy,hβ.1,hβ.2]
  · intro t hv
    calc
      _ ≤ D * FirstStretch.freq L := ha t hv
      _ = D * exp d.hi * (exp (-d.hi) * FirstStretch.freq L) := by
        rw [mul_assoc D,← mul_assoc (exp _),← exp_add,add_neg_cancel,exp_zero,one_mul]
      _ ≤ _ := mul_le_mul hDu (hr t hv).1 (by positivity) hC.le
  · intro t hv
    obtain ⟨β,hβ,hm⟩ := hq t hv
    have hw : 0 < waveAt L f t := (mul_pos (exp_pos _) hF).trans_le (hr t hv).1
    have hx : D * (noise L + FirstStretch.freq L ^ 2) ≤ d.lower * waveAt L f t := by
      calc
        _ ≤ 2*D*noise L := by
          have h₂ := (noise_bounds (L := L) hl).2.2
          linarith only [mul_le_mul_of_nonneg_left h₂ hD]
        _ ≤ d.lower * exp (-d.hi) * FirstStretch.freq L := h₁
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hr t hv).1 hc.le
    obtain ⟨hx,hy⟩ := abs_le.mp (hm.trans hx)
    constructor <;> linarith only [hx,hy,mul_le_mul_of_nonneg_right hβ.1 hw.le,
      mul_le_mul_of_nonneg_right hβ.2 hw.le]
  · intro t h₁ u h₂
    exact (hLip t h₁ u h₂).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hDC hF.le) (abs_nonneg _))

end GsqgSingular.FirstProfile
