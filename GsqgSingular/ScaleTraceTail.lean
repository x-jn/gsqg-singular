/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.ScaleTraceCap

@[expose] public section

/-!
# Exact upper distribution of minus curl at the origin

We bound the measure of superlevel sets and show that the normalization
is attained up to a constant on arbitrarily high levels. No monotonicity
in time is required.
-/

noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology ENNReal
namespace GsqgSingular.StripLimit.ScaleTrace
open SmoothStability SmoothLimit Terminal Scales LayerScale

variable {b S y τ C d : ℝ} {v : Velocity}

def tailWeight (y : ℝ) : ℝ :=
  exp (16/25 * log y - (468/25) * √(log y))

def tail (S : ℝ) (v : Velocity) (y : ℝ) : ℝ :=
  volume.real {t ∈ Ico 0 S | y < rotation (v t) 0} * tailWeight y

def SharpTail (S : ℝ) (v : Velocity) : Prop :=
  ∃ c > 0, ∃ C > 0, (∃ᶠ y in atTop, c ≤ tail S v y) ∧
    ∀ᶠ y in atTop, tail S v y ≤ C

theorem SharpTail.positive (h : SharpTail S v) :
    0 < limsup (tail S v) atTop := by
  obtain ⟨c,hc,C,_,hl,hu⟩ := h
  rw [limsup_eq]
  refine hc.trans_le (le_csInf ⟨C,hu⟩ ?_)
  intro x hx
  change ∀ᶠ y in atTop, tail S v y ≤ x at hx
  obtain ⟨y,hy,hx'⟩ := (hl.and_eventually hx).exists
  exact hy.trans hx'

theorem tailWeight_pos (y : ℝ) : 0 < tailWeight y := exp_pos _

theorem invert_weight (hy : 1 ≤ y) (ht : 0 < τ) (hC : 1 ≤ C)
    (h : topWeight τ * y ≤ C) : τ * tailWeight y ≤ C := by
  have hy₀ := zero_lt_one.trans_le hy
  have hC₀ := zero_lt_one.trans_le hC
  have hl := Real.log_nonneg hC
  rw [← Real.log_le_log_iff (mul_pos ht (tailWeight_pos y)) hC₀,
    Real.log_mul ht.ne' (tailWeight_pos y).ne',tailWeight,log_exp]
  by_cases he : (16/25)*log y ≤ log τ⁻¹
  · rw [log_inv] at he
    linarith only [he,hl,Real.sqrt_nonneg (log y)]
  have hs : √(log τ⁻¹) ≤ (4/5)*√(log y) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (Real.log_nonneg hy)]
    linarith only [he]
  have h' := Real.log_le_log (mul_pos (topWeight_pos _) hy₀) h
  rw [Real.log_mul (topWeight_pos _).ne' hy₀.ne',topWeight,log_exp] at h'
  linarith only [h',hs,hl]

theorem Cap.tail_upper (h : Cap b S v) (hb : 0 < b) (hS : 0 < S) :
    ∃ C > 0, ∀ᶠ y in atTop, tail S v y ≤ C := by
  obtain ⟨K,_,hu⟩ := h.top_upper hb hS
  obtain ⟨s,hs,hs'⟩ := (nhdsLT_basis S).eventually_iff.mp hu
  obtain ⟨L,hL,D,hD,h⟩ := h
  obtain ⟨i,hi,hi'⟩ := (h.and ((tendsto_scaled_window hb hD 39).eventually
    (Ioo_mem_nhdsGT (sub_pos.mpr hs)))).exists
  let B := L * H b i + L * H b (i+1)
  let C := max 1 K
  have hC : 1 ≤ C := le_max_left _ _
  have hC₀ := zero_lt_one.trans_le hC
  refine ⟨C,hC₀,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop B] with y hy hyB
  have hsub : {t ∈ Ico 0 S | y < rotation (v t) 0} ⊆ Ico (S-C/tailWeight y) S := by
    intro t ht
    have hτ := sub_pos.mpr ht.1.2
    have ht' : s < t := by
      by_contra! hle
      have hw := hi'.2.le.trans (sub_le_sub_left hle S)
      have hl := hi t ht.1 hw
      have hn : exp (-40 * ((S-t) / (D * window b 39 i))) ≤ 1 :=
        exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
          (div_pos hτ (mul_pos hD (window_pos _ _ _))).le)
      have hle' := mul_le_of_le_one_right (H_pos b (i+1)).le hn
      exact (not_lt_of_ge ((hl.trans (add_le_add (le_refl _)
        (mul_le_mul_of_nonneg_left hle' hL.le))).trans hyB)) ht.2
    have hi'' : topWeight (S-t) * y ≤ C :=
      (mul_le_mul_of_nonneg_left ht.2.le (topWeight_pos _).le).trans
        ((hs' ⟨ht',ht.1.2⟩).trans (le_max_right _ _))
    have hle := (le_div_iff₀ (tailWeight_pos y)).mpr (invert_weight hy hτ hC hi'')
    exact ⟨by linarith only [hle],ht.1.2⟩
  have hfin : volume (Ico (S-C/tailWeight y) S) ≠ ⊤ := measure_Ico_lt_top.ne
  have hm := measureReal_mono hsub hfin
  rw [Real.volume_real_Ico_of_le (sub_le_self S (div_pos hC₀ (tailWeight_pos y)).le),
    sub_sub_cancel] at hm
  exact (le_div_iff₀ (tailWeight_pos y)).mp hm

private theorem tail_calibration (hb : 0 < b) (hd : 0 < d) :
    ∃ k > 0, ∀ᶠ i in atTop, k ≤ window b 39 i * tailWeight (d*H b (i+1)) := by
  refine ⟨exp ((16/25)*log d + b^2 - 468/25),exp_pos _,?_⟩
  filter_upwards [(tendsto_log_L hb).eventually_ge_atTop (log d)] with i hi
  have hs : √(log (d * H b (i+1))) ≤ (25/12)*log (L b i) + 1 := by
    have hx := log_L_pos hb i
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [Real.log_mul hd.ne' (H_pos _ _).ne',log_H,log_L_succ]
    linarith only [hi,hx,sq_nonneg b]
  rw [← exp_log (window_pos b 39 i),tailWeight,← exp_add,exp_le_exp,log_window,
    Real.log_mul hd.ne' (H_pos _ _).ne',log_H_step]
  rw [Real.log_mul hd.ne' (H_pos _ _).ne',log_H_step] at hs
  linarith only [hs]

theorem Active.tail_lower (h : Active b S v) (hb : 0 < b) (hS : 0 < S) :
    ∃ c > 0, ∃ᶠ y in atTop, c ≤ tail S v y := by
  obtain ⟨c,hc,d,hd,h⟩ := h
  obtain ⟨k,hk,hcal⟩ := tail_calibration hb (half_pos hc)
  have ht : Tendsto (fun i => c/2 * H b (i+1)) atTop atTop :=
    ((tendsto_H hb).const_mul_atTop (half_pos hc)).comp (tendsto_add_atTop_nat 1)
  refine ⟨d*k,mul_pos hd hk,ht.frequently (Eventually.frequently ?_)⟩
  filter_upwards [h,hcal,(tendsto_scaled_window hb hd 39).eventually
    (Ioo_mem_nhdsGT hS)] with i hi hi' hw
  let y := c/2 * H b (i+1)
  let E := {t ∈ Ico 0 S | y < rotation (v t) 0}
  have hl : (0:ℝ) ≤ S-d*window b 39 i := sub_nonneg.mpr hw.2.le
  have hsub : Ioo (S-d*window b 39 i) S ⊆ E := fun t ht' =>
    ⟨⟨hl.trans ht'.1.le,ht'.2⟩,
      (mul_lt_mul_of_pos_right (half_lt_self hc) (H_pos _ _)).trans_le (hi t ht')⟩
  have hfin : volume E ≠ ⊤ := (measure_mono (show E ⊆ Ico 0 S from
    fun _ hx => hx.1)).trans_lt measure_Ico_lt_top |>.ne
  have hm := measureReal_mono hsub hfin
  rw [Real.volume_real_Ioo_of_le (sub_le_self _ hw.1.le),sub_sub_cancel] at hm
  change d*k ≤ volume.real E * tailWeight y
  refine (mul_le_mul_of_nonneg_left hi' hd.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hm (tailWeight_pos y).le

theorem sharp_tail (hb : 0 < b) (hS : 0 < S) (ha : Active b S v) (hu : Cap b S v) :
    SharpTail S v := by
  obtain ⟨c,hc,hl⟩ := ha.tail_lower hb hS
  obtain ⟨C,hC,hu'⟩ := hu.tail_upper hb hS
  exact ⟨c,hc,C,hC,hl,hu'⟩

variable {α c first R ρ γ Γ P A : ℝ} {g : Rows} {q : Profile} {θ : ℕ → Path}
variable {u : ℕ → Velocity} {f : ℕ → Smooth} {p : Smooth} {φ : ℕ → ℕ}
variable {χ : Path}

theorem actual_tail (ha : 1 < α) (hu : α < 2) (hb : 40 ≤ b)
    (hf : 0 < first) (hρ : 0 < ρ) (hR : 0 < R)
    (hγ : 0 < γ) (hΓ : 0 < Γ) (hA : 0 < A)
    (hs : ∀ n, Solves α (f n).val (T b) (θ n) (u n))
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c C n (g n))
    (hw : ∀ n, EndStretch b γ Γ A n (g n)) (hq : Geometry b first ρ R g q)
    (hφ : StrictMono φ) (hc : Tendsto (f ∘ φ) atTop (𝓝 p))
    (hm : Maximal α (center p.val) χ v)
    (hl : lifetime α (center p.val) = ENNReal.ofReal (T b)) (hP : 0 < P) :
    SharpTail P (fun t => (T b / P) • v (T b / P * t)) := by
  have hb₀ : 0 < b := by linarith
  have hp := div_pos (T_pos b) hP
  have heq := div_mul_cancel₀ (T b) hP.ne'
  have hwin := actual_active ha hu hb₀ hf hρ hR hΓ hA hs he hg hw hq hφ hc hm hl
  have hcap := actual_cap ha hu hb hf hρ hR hγ hA hs he hg hw hq hφ hc hm hl
  exact sharp_tail hb₀ hP (hwin.rescale hp heq) (hcap.rescale hp heq)

end GsqgSingular.StripLimit.ScaleTrace
