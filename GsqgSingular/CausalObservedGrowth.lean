/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedCompare
public import GsqgSingular.CausalObservedAxisRate

@[expose] public section

/-!
# A one-sided inverse-time bound without a differentiability hypothesis
on the limiting vorticity

The logarithmic growth of an old frame is Lipschitz at its own rate.
Its next strip is therefore active whenever the remaining time does
not exceed the inverse of that rate.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.Causal.Observed.Shear

open MovingFrame Scales FrameChain

variable {α b c C D a τ t K κ : ℝ} {n i : ℕ} {y : ℕ → Stage b}
  {Y : ℕ → ℕ → Stage b} {N : ℕ → ℕ} {M : ℝ → Mat}

theorem stretch_log (h : (y i).admissible c C τ i) (ht : t ∈ Icc 0 (T b)) :
    Real.log ((y i).F.g (T b)) - Real.log ((y i).F.g t) ≤
      2*(C*H b i)*(T b - t) := by
  have hd (r : ℝ) (hr : r ∈ Icc 0 (T b)) :
      HasDerivWithinAt (fun s => Real.log ((y i).F.g s))
        (chi ((y i).M r) ((y i).F.e r)) (Icc 0 (T b)) r := by
    have hp := ((y i).F.positive r hr).ne'
    exact ((((y i).F.dg r hr).log hp).congr_deriv (mul_div_cancel_right₀ _ hp))
  have hbound (r : ℝ) (hr : r ∈ Icc 0 (T b)) :
      ‖chi ((y i).M r) ((y i).F.e r)‖ ≤ 2*(C*H b i) := by
    rw [Real.norm_eq_abs]
    have he := FirstStretch.unit_norm ((y i).F.unit _ hr)
    exact (FirstStretch.dot_matrix _ _ _).trans
      ((mul_le_of_le_one_right (by positivity) he).trans
        ((mul_le_of_le_one_right (by positivity) he).trans
          (mul_le_mul_of_nonneg_left (h.size r hr) (by norm_num))))
  have h₁ := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbound
    ht (right_mem_Icc.mpr (T_pos b).le)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2)] at h₁
  exact (le_abs_self _).trans h₁

theorem speed_lower (h : (y i).admissible c C τ i)
    (hα : 0 < α) (hu : α < 2) (hC : 0 < C) (ht : t ∈ Icc 0 (T b))
    (hs : H b i * (T b-t) ≤ 1) :
    Real.exp (-4*C)*H b (i+1) ≤ (y i).speed α i t := by
  have h₁ := stretch_log h ht
  have hg := (y i).F.positive t ht
  have hT := (y i).F.positive _ (right_mem_Icc.mpr (T_pos b).le)
  rw [Stage.speed,TimeChange.speed,mul_comm (Real.exp _),
    Real.rpow_def_of_pos (div_pos hg hT),Real.log_div hg.ne' hT.ne']
  apply mul_le_mul_of_nonneg_left _ (H_pos _ _).le
  rw [Real.exp_le_exp]
  have hlog : -2*C ≤ Real.log ((y i).F.g t) - Real.log ((y i).F.g (T b)) := by
    linarith only [h₁,mul_le_mul_of_nonneg_left hs hC.le]
  linarith only [mul_le_mul_of_nonneg_right hlog hα.le,mul_lt_mul_of_pos_left hu hC]

def lower (a C : ℝ) := a * Real.exp (-4*C)/2

theorem lower_pos (ha : 0 < a) (C : ℝ) : 0 < lower a C := by
  unfold lower
  positivity

theorem Increments.timed (h : Increments b α a D n y t) (hb : 8 ≤ b)
    (hα : 0 < α) (hu : α < 2) (ha : 0 < a) (hC : 0 < C)
    (hm : ∀ j ≤ n, (y j).admissible c C τ j) (hi : i < n)
    (ht : t ∈ Ico 0 (T b)) (hsmall : (2*C+2)*(T b-t) ≤ lower a C)
    (h₁ : H b i ≤ (T b-t)⁻¹) (h₂ : (T b-t)⁻¹ < H b (i+1)) :
    lower a C ≤ curl ((y n).M t)*(T b-t) := by
  have ht' : t ∈ Icc 0 (T b) := ⟨ht.1,ht.2.le⟩
  have ht₀ := sub_pos.mpr ht.2
  have h₀ : ‖(y 0).M t‖ ≤ C := by simpa using (hm 0 (Nat.zero_le _)).size _ ht'
  have h₁' : H b i * (T b-t) ≤ 1 := by
    simpa only [inv_mul_cancel₀ ht₀.ne'] using mul_le_mul_of_nonneg_right h₁ ht₀.le
  have h₂' : 1 ≤ H b (i+1) * (T b-t) := by
    simpa only [inv_mul_cancel₀ ht₀.ne'] using mul_le_mul_of_nonneg_right h₂.le ht₀.le
  have hl := speed_lower (hm i hi.le) hα hu hC ht' h₁'
  have hh := (mul_le_mul_of_nonneg_left hl ha.le).trans (h.curl_lower hb ha hi h₀)
  unfold lower at *
  linarith only [hsmall,mul_le_mul_of_nonneg_right hh ht₀.le,
    mul_le_mul_of_nonneg_left h₂' (mul_nonneg ha.le (Real.exp_pos (-4*C)).le)]

theorem near_time (hδ : 0 < τ) :
    ∀ᶠ t in 𝓝[<] (T b), t ∈ Ico 0 (T b) ∧ T b-t ≤ τ := by
  have h₁ : ∀ᶠ t in 𝓝 (T b), 0 < t := lt_mem_nhds (T_pos b)
  have h₂ : ∀ᶠ t in 𝓝 (T b), T b-τ < t := lt_mem_nhds (sub_lt_self _ hδ)
  filter_upwards [h₁.filter_mono nhdsWithin_le_nhds,h₂.filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin] with t ht h ht'
  exact ⟨⟨ht.le,ht'⟩,by linarith only [h]⟩

theorem curl_lower (hb : 8 ≤ b) (hα : 0 < α) (hu : α < 2) (ha : 0 < a) (hC : 0 < C)
    (hN : Tendsto N atTop atTop)
    (hm : ∀ n, ∀ j ≤ N n, (Y n j).admissible c C τ j)
    (hs : ∀ n, ∀ t ∈ Icc 0 (T b), Increments b α a D (N n) (Y n) t)
    (hM : ∀ t ∈ Ico 0 (T b), Tendsto (fun n => (Y n (N n)).M t) atTop (𝓝 (M t))) :
    ∀ᶠ t in 𝓝[<] (T b), lower a C ≤ curl (M t)*(T b-t) := by
  have hb₀ : 0 < b := by linarith
  have hp := lower_pos ha C
  filter_upwards [near_time (b := b) (show 0 < min 1 (lower a C/(2*C+2)) by positivity)]
    with t ht
  obtain ⟨ht,h₁⟩ := ht
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp h₁
  have hp' : (2*C+2)*(T b-t) ≤ lower a C := (le_div_iff₀' (by positivity : 0 < 2*C+2)).mp h₂
  obtain ⟨i,hi,hj⟩ := Turn.height_crossing hb₀ (one_le_inv₀ (sub_pos.mpr ht.2) |>.mpr h₁)
  refine ge_of_tendsto ((continuous_curl.continuousAt.tendsto.comp (hM t ht)).mul_const (T b-t)) ?_
  filter_upwards [hN.eventually_ge_atTop (i+1)] with n hn
  exact (hs n _ ⟨ht.1,ht.2.le⟩).timed hb hα hu ha hC (hm n) hn ht hp' hi hj

end GsqgSingular.Causal.Observed.Shear
