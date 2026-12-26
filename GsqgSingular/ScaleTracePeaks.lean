/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.ScaleTracePower

@[expose] public section

/-!
# A sharp upper envelope at the terminal time

The reciprocal weight is τ^(-25/16) exp((585/16) √log(1/τ)).
We use minus curl at the origin.
On a crossing interval only one layer needs its full exponential profile.
-/

noncomputable section
open Set Filter Real
open scoped Topology
namespace GsqgSingular.StripLimit.ScaleTrace
open Terminal Scales

variable {b S P a τ σ d : ℝ} {v : Velocity}

def topWeight (τ : ℝ) : ℝ :=
  exp (25/16 * log τ - (585/16) * √(log τ⁻¹))

def topCurl (S : ℝ) (v : Velocity) (t : ℝ) : ℝ :=
  topWeight (S-t) * rotation (v t) 0

def Peaks (S : ℝ) (v : Velocity) : Prop :=
  ∃ c > 0, ∃ C > 0, (∃ᶠ t in 𝓝[<] S, c ≤ topCurl S v t) ∧
    ∀ᶠ t in 𝓝[<] S, topCurl S v t ≤ C

theorem Peaks.positive (h : Peaks S v) :
    0 < limsup (topCurl S v) (𝓝[<] S) := by
  obtain ⟨c,hc,C,_,hl,hu⟩ := h
  rw [limsup_eq]
  refine hc.trans_le (le_csInf ⟨C,hu⟩ ?_)
  intro x hx
  change ∀ᶠ t in 𝓝[<] S, topCurl S v t ≤ x at hx
  obtain ⟨t,ht,hx'⟩ := (hl.and_eventually hx).exists
  exact ht.trans hx'

/-- One exponential term and a plateau bound, valid even for times
outside the single-layer activation interval. -/
def Cap (b S : ℝ) (v : Velocity) : Prop :=
  ∃ K > 0, ∃ D > 0, ∀ᶠ i in atTop, ∀ t ∈ Ico 0 S, D * window b 39 i ≤ S-t →
    rotation (v t) 0 ≤ K * H b i +
      K * (H b (i+1) * exp (-40 * ((S-t) / (D * window b 39 i))))

theorem Cap.rescale (h : Cap b S v) (hp : 0 < a) (he : a*P = S) :
    Cap b P (fun t => a • v (a*t)) := by
  obtain ⟨K,hK,D,hD,h⟩ := h
  refine ⟨a*K,mul_pos hp hK,D/a,div_pos hD hp,?_⟩
  filter_upwards [h] with i hi
  intro t ht hτ
  have ht' : a*t ∈ Ico 0 S := ⟨mul_nonneg hp.le ht.1,(mul_lt_mul_of_pos_left ht.2 hp).trans_eq he⟩
  have h₁ := mul_le_mul_of_nonneg_left hτ hp.le
  rw [mul_sub,he,← mul_assoc a,mul_div_cancel₀ _ hp.ne'] at h₁
  have h₂ : (P-t) / (D/a * window b 39 i) = (S-a*t) / (D * window b 39 i) := by
    rw [← mul_div_mul_left _ _ hp.ne',mul_sub,he,← mul_assoc a,mul_div_cancel₀ _ hp.ne']
  have h₃ : rotation (a • v (a*t)) 0 = a * rotation (v (a*t)) 0 := by
    rw [rotation,rotation,fderiv_const_smul_field,mul_sub]
    rfl
  rw [h₂,h₃,mul_assoc a K,mul_assoc a K,← mul_add]
  exact mul_le_mul_of_nonneg_left (hi _ ht' h₁) hp.le

theorem topWeight_pos (τ : ℝ) : 0 < topWeight τ := exp_pos _

theorem topWeight_mono (hτ : 0 < τ) (hle : τ ≤ σ) :
    topWeight τ ≤ topWeight σ := by
  rw [topWeight,topWeight,exp_le_exp]
  have h₁ := Real.log_le_log hτ hle
  have h₂ := Real.sqrt_le_sqrt (Real.log_le_log
    (inv_pos.mpr (hτ.trans_le hle)) (inv_anti₀ hτ hle))
  linarith only [h₁,h₂]

theorem topWeight_offset (hσ : 0 < σ) (hle : σ ≤ τ) (hτ : τ ≤ 1)
    (hs : 1 ≤ √(log σ⁻¹)) :
    topWeight τ * exp (-40 * (τ / σ)) ≤ topWeight σ := by
  have hτ₀ := hσ.trans_le hle
  have hσ₁ := hle.trans hτ
  have h₁ := Real.log_le_log (inv_pos.mpr hτ₀) (inv_anti₀ hσ hle)
  have h₂ := Real.sqrt_le_sqrt h₁
  have h₃ := mul_nonneg (sub_nonneg.mpr h₂)
    (sub_nonneg.mpr (hs.trans (le_add_of_nonneg_right (Real.sqrt_nonneg (log τ⁻¹)))))
  have h₄ := Real.sq_sqrt (Real.log_nonneg ((one_le_inv₀ hτ₀).mpr hτ))
  have h₅ := Real.sq_sqrt (Real.log_nonneg ((one_le_inv₀ hσ).mpr hσ₁))
  have h₆ := Real.log_le_sub_one_of_pos (div_pos hτ₀ hσ)
  rw [log_div hτ₀.ne' hσ.ne'] at h₆
  rw [topWeight,topWeight,← exp_add,exp_le_exp]
  linarith only [h₃,h₄,h₅,h₆,div_pos hτ₀ hσ,log_inv τ,log_inv σ]

private theorem at_window_bounds (hb : 0 < b) (hd : 0 < d) :
    ∃ k > 0, ∃ K > 0, ∀ᶠ i in atTop,
      1 ≤ √(log (d*window b 39 i)⁻¹) ∧
      topWeight (d*window b 39 i) * H b (i+1) ∈ Icc k K := by
  let B := (25/16)*(log d + b^2)
  refine ⟨exp B,exp_pos _,exp (B+(585/16)*40),exp_pos _,?_⟩
  filter_upwards [(tendsto_log_L hb).eventually_ge_atTop 60,
    (tendsto_log_L hb).eventually_ge_atTop (log d + (25/9)*b^2 + 1600),
    (tendsto_log_L hb).eventually_ge_atTop (-log d)] with i hi hi' hi''
  let x := log (L b i)
  let y := log (d * window b 39 i)⁻¹
  have hx : 0 < x := log_L_pos hb _
  have hy : y = (25/9)*(x^2-b^2)-39*x-log d := by
    unfold y x
    rw [log_inv,Real.log_mul hd.ne' (window_pos _ _ _).ne',log_window,log_H]
    ring
  have h₁ : ((5/3)*x-40)^2 ≤ y := by
    rw [hy]
    unfold x
    linarith only [hi,hi']
  have h₂ : 1 ≤ (5/3)*x-40 := by unfold x; linarith only [hi]
  have h₃ := (Real.le_sqrt' (zero_lt_one.trans_le h₂)).mpr h₁
  have h₄ : √y ≤ (5/3)*x := by
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (by norm_num) hx.le,?_⟩
    rw [hy]
    unfold x
    linarith only [hi,hi'',sq_nonneg b]
  refine ⟨h₂.trans h₃,?_⟩
  rw [topWeight,← exp_log (H_pos b (i+1)),← exp_add,mem_Icc,exp_le_exp,exp_le_exp,
    Real.log_mul hd.ne' (window_pos _ _ _).ne',log_window,log_H_step]
  unfold x y at h₃ h₄
  unfold B
  constructor <;> linarith only [h₃,h₄]

theorem Active.top_lower (h : Active b S v) (hb : 0 < b) :
    ∃ k > 0, ∃ᶠ t in 𝓝[<] S, k ≤ topCurl S v t := by
  obtain ⟨c,hc,d,hd,h⟩ := h
  let D := d/2
  have hD : 0 < D := half_pos hd
  obtain ⟨k,hk,_,_,hwin⟩ := at_window_bounds hb hD
  have ht : Tendsto (fun i => S - D*window b 39 i) atTop (𝓝[<] S) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun _ =>
      sub_lt_self _ (mul_pos hD (window_pos _ _ _))⟩
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := S)).sub (tendsto_nhdsWithin_iff.mp
        (tendsto_scaled_window hb hD 39)).1
  refine ⟨c*k,mul_pos hc hk,ht.frequently (Eventually.frequently ?_)⟩
  filter_upwards [h,hwin] with i hi hi'
  have hlt : D*window b 39 i < d*window b 39 i :=
    mul_lt_mul_of_pos_right (half_lt_self hd) (window_pos _ _ _)
  have hl := hi _ (show S-D*window b 39 i ∈ Ioo (S-d*window b 39 i) S from
    ⟨sub_lt_sub_left hlt _,sub_lt_self _ (mul_pos hD (window_pos _ _ _))⟩)
  change c*k ≤ topCurl S v (S-D*window b 39 i)
  rw [topCurl,sub_sub_cancel]
  refine (mul_le_mul_of_nonneg_left hi'.2.1 hc.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hl (topWeight_pos _).le

theorem Cap.top_upper (h : Cap b S v) (hb : 0 < b) (hS : 0 < S) :
    ∃ K > 0, ∀ᶠ t in 𝓝[<] S, topCurl S v t ≤ K := by
  obtain ⟨K,hK,D,hD,h⟩ := h
  obtain ⟨_,_,C,hC,hwin⟩ := at_window_bounds hb hD
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and hwin)
  have ht := (tendsto_nhdsWithin_iff.mp (tendsto_scaled_window hb hD 39)).1
  refine ⟨K*C+K*C,add_pos (mul_pos hK hC) (mul_pos hK hC),?_⟩
  filter_upwards [Ioo_mem_nhdsLT (sub_lt_self S (mul_pos hD (window_pos b 39 N))),
    Ioo_mem_nhdsLT (sub_lt_self S one_pos),Ioo_mem_nhdsLT hS] with t ht' hsmall hmem
  have ht₀ := sub_pos.mpr ht'.2
  have ht₁ : S-t ≤ 1 := by linarith only [hsmall.1]
  obtain ⟨i,hi,hlo,hhi⟩ := window_crossing (N := N) ht ht₀
    (show S-t < D*window b 39 N by linarith only [ht'.1])
  have hj := hi.trans (Nat.le_succ i)
  have h₁ := (hN _ hj).1 t (Ioo_subset_Ico_self hmem) hlo
  have h₂ := topWeight_offset (mul_pos hD (window_pos _ _ _)) hlo ht₁ (hN _ hj).2.1
  unfold topCurl
  refine (mul_le_mul_of_nonneg_left h₁ (topWeight_pos _).le).trans ?_
  rw [mul_add]
  apply add_le_add
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (topWeight_mono ht₀ hhi) (H_pos _ _).le).trans
        (hN i hi).2.2.2) hK.le
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right h₂ (H_pos b (i+1+1)).le).trans (hN _ hj).2.2.2) hK.le)
    exact le_of_eq (by ring)

theorem peaks (hb : 0 < b) (hS : 0 < S) (ha : Active b S v) (hu : Cap b S v) :
    Peaks S v := by
  obtain ⟨c,hc,hl⟩ := ha.top_lower hb
  obtain ⟨C,hC,hu'⟩ := hu.top_upper hb hS
  exact ⟨c,hc,C,hC,hl,hu'⟩

end GsqgSingular.StripLimit.ScaleTrace
