/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.SharpTrainEffective
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# Scalar estimates for a critical norm

The moving lower cutoff produces a positive term r/H. Pairing it with
the derivative of the factor 1/√X yields the doubled coefficient for the
upper limit of the accumulated cost.
-/

noncomputable section
open Set Real Filter
open scoped Topology
namespace GsqgSingular.SharpTrain

variable {T t s b r k D : ℝ} {H Q Y : ℝ → ℝ}

/-- Logarithmic time, used only strictly before T. -/
def logTime (T t : ℝ) := log (1/(T-t))

theorem logTime_tendsto (T : ℝ) : Tendsto (logTime T) (𝓝[<] T) atTop := by
  refine tendsto_atTop.2 fun x => ?_
  have hq : 0 < 1 / exp x := by positivity
  filter_upwards [Ioo_mem_nhdsLT (sub_lt_self T hq)] with t ht
  have hy := sub_pos.mpr ht.2
  have hh : T-t < 1 / exp x := by linarith only [ht.1]
  have hr : exp x ≤ 1 / (T-t) := by
    rw [le_div_iff₀ hy,mul_comm]
    exact ((lt_div_iff₀ (exp_pos _)).mp hh).le
  simpa only [logTime,log_exp] using log_le_log (exp_pos _) hr

theorem logTime_derivative (ht : t < T) : HasDerivAt (logTime T) (1/(T-t)) t := by
  have h : HasDerivAt (fun x => T-x) (-1) t := by
    simpa only [Pi.sub_apply,zero_sub] using! (hasDerivAt_const t T).sub (hasDerivAt_id' t)
  have he : logTime T = fun x => -log (T-x) := by funext x; simp [logTime]
  rw [he]
  simpa only [neg_div,neg_neg] using! (h.log (sub_pos.mpr ht).ne').neg

/-- A differentiable function with eventually nonpositive derivative
is bounded above on a terminal interval. -/
theorem terminal_cap {g : ℝ → ℝ}
    (h : ∀ᶠ t in 𝓝[<] T, ∃ d, HasDerivAt g d t ∧ d ≤ 0) :
    ∃ C, ∀ᶠ t in 𝓝[<] T, g t ≤ C := by
  obtain ⟨a,ha,hs⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp h
  have hh (t : ℝ) (ht : t ∈ Ico a T) : ∃ d, HasDerivAt g d t ∧ d ≤ 0 := hs ht
  have hm : AntitoneOn g (Ico a T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ico ..)
    · intro t ht
      obtain ⟨_,hd,_⟩ := hh t ht
      exact hd.continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨_,hd,_⟩ := hh t (interior_subset ht)
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨_,hd,hz⟩ := hh t (interior_subset ht)
      exact hd.deriv.trans_le hz
  refine ⟨g a,?_⟩
  filter_upwards [Ioo_mem_nhdsLT (show a < T from ha)] with t ht
  exact hm ⟨le_rfl,ha⟩ ⟨ht.1.le,ht.2⟩ ht.1.le

/-- Basic square-root cost. Here H is the square root of a shifted
logarithm of the high Sobolev norm. -/
theorem terminal_lower (hr : 0 < r) (hk : 0 < k) (hD : 0 ≤ D)
    (hd : ∀ᶠ t in 𝓝[<] T, √(r * logTime T t) ≤ H t ∧
      ∃ d, HasDerivAt H d t ∧ HasDerivAt Q (Y t) t ∧ 2*d ≤ k*Y t + D) :
    ∃ C, ∀ᶠ t in 𝓝[<] T, 2*√r/k * √(logTime T t) ≤ Q t + C := by
  let G (x : ℝ) := 2 * H x - k * Q x - D*x
  have hg : ∀ᶠ t in 𝓝[<] T, ∃ d, HasDerivAt G d t ∧ d ≤ 0 := by
    filter_upwards [hd] with t ht
    obtain ⟨d,h₁,h₂,h₃⟩ := ht.2
    exact ⟨_, ((h₁.const_mul 2).sub (h₂.const_mul k)).sub
      ((hasDerivAt_id' t).const_mul D), by linarith only [h₃]⟩
  obtain ⟨C,hC⟩ := terminal_cap hg
  refine ⟨(C+D*T)/k,?_⟩
  filter_upwards [hd,hC,self_mem_nhdsWithin] with t ht hh htT
  rw [div_mul_eq_mul_div, add_div' _ _ _ hk.ne', div_le_div_iff_of_pos_right hk]
  have hr' := ht.1
  rw [sqrt_mul hr.le] at hr'
  unfold G at hh
  linarith only [hr',hh,mul_le_mul_of_nonneg_left (show t ≤ T from le_of_lt htT) hD]

private theorem budget {h u w d y q : ℝ}
    (hr : 0 < r) (hk : 0 < k) (hu : 0 < u) (hh : 0 < h) (hw : 0 < w)
    (hd : 2*d + r*w/h ≤ k*y + D*w/u^2) (hq : q ≤ b*u) :
    ((2*d-k*y)*u - (2*h-k*q+2*D)*(w/(2*u)))/u^2 +
      (2*√r-k*b/2)*(w/u^2) ≤ 0 := by
  have h₁ : 2*√r*u-h-r*u^2/h ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hh]
    have he : (√r)^2*u^2 = r*u^2 := by rw [sq_sqrt hr.le]
    nlinarith only [he,sq_nonneg (h-√r*u)]
  have h₂ : k/2 * (q-b*u) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hq)
  calc
    _ = (2*d+r*w/h-(k*y+D*w/u^2))/u +
        (2*√r*u-h-r*u^2/h + k/2 * (q-b*u)) * (w/u^3) := by
      field_simp
      ring
    _ ≤ 0 := add_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hd) hu.le)
      (mul_nonpos_of_nonpos_of_nonneg (add_nonpos h₁ h₂) (by positivity))

/-- A positive drift in the root estimate forces a larger limsup.
The conclusion excludes every smaller eventual upper bound. -/
theorem terminal_limsup (hr : 0 < r) (hk : 0 < k) (hD : 0 ≤ D)
    (hd : ∀ᶠ t in 𝓝[<] T, 0 < H t ∧
      ∃ d, HasDerivAt H d t ∧ HasDerivAt Q (Y t) t ∧
        2*d + r*(1/(T-t))/H t ≤ k*Y t + D*(1/(T-t))/logTime T t)
    (hb : b < 2*(2*√r/k)) :
    ¬∀ᶠ t in 𝓝[<] T, Q t ≤ b * √(logTime T t) := by
  intro hq
  let L := 2*√r-k*b/2
  have hL : 0 < L := by
    rw [← mul_div_assoc,lt_div_iff₀ hk] at hb
    unfold L
    linarith only [hb]
  let G (t) := (2*H t - k*Q t + 2*D) / √(logTime T t) + L*log (logTime T t)
  have hx := (logTime_tendsto T).eventually (eventually_gt_atTop 0)
  have hg : ∀ᶠ t in 𝓝[<] T, ∃ d, HasDerivAt G d t ∧ d ≤ 0 := by
    filter_upwards [hd,hq,hx,self_mem_nhdsWithin] with t ht hq' hp htT
    obtain ⟨hp',d,hH,hQ,hb'⟩ := ht
    have ha := logTime_derivative (show t < T from htT)
    have hs := sqrt_pos.2 hp
    have h₁ := ((hH.const_mul 2).sub (hQ.const_mul k)).add_const (2*D)
    refine ⟨_, ((h₁.div (ha.sqrt hp.ne') hs.ne').add ((ha.log hp.ne').const_mul L)), ?_⟩
    have he := budget (D := D) (d := d) (y := Y t) hr hk hs hp' (one_div_pos.mpr (sub_pos.mpr (show t < T from htT)))
      (by rw [sq_sqrt hp.le]; exact hb') hq'
    rw [sq_sqrt hp.le] at he
    simpa only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply,sq_sqrt hp.le] using he
  obtain ⟨C,hC⟩ := terminal_cap hg
  have ht := (tendsto_log_atTop.comp (logTime_tendsto T)).eventually
    (eventually_gt_atTop ((C+k*b)/L))
  obtain ⟨t,hq',h₀,h₁,hp,h₂⟩ := (hq.and (hd.and (hC.and (hx.and ht)))).exists
  have hs := sqrt_pos.2 hp
  have h₃ : -k*b ≤ (2*H t-k*Q t+2*D) / √(logTime T t) := by
    rw [le_div_iff₀ hs]
    linarith only [hD,h₀.1,mul_le_mul_of_nonneg_left hq' hk.le]
  unfold G at h₁
  change (C+k*b)/L < log (logTime T t) at h₂
  linarith only [h₁,h₃,(div_lt_iff₀ hL).mp h₂]

/-- The larger limsup for the primitive implies a pointwise peak test. -/
theorem terminal_peak (c : ℝ)
    (hd : ∀ᶠ t in 𝓝[<] T, HasDerivAt Q (Y t) t)
    (hq : ∀ a < 2*c, ¬∀ᶠ t in 𝓝[<] T, Q t ≤ a * √(logTime T t)) (hb : b < c) :
    ¬∀ᶠ t in 𝓝[<] T, (T-t)*√(logTime T t)*Y t ≤ b := by
  intro hs
  let G (t) := Q t - 2*b*√(logTime T t)
  have hg : ∀ᶠ t in 𝓝[<] T, ∃ d, HasDerivAt G d t ∧ d ≤ 0 := by
    filter_upwards [hd,hs,(logTime_tendsto T).eventually (eventually_gt_atTop 0),
      self_mem_nhdsWithin] with t ht hh hp htT
    have hy := sub_pos.mpr (show t < T from htT)
    have hx := sqrt_pos.2 hp
    refine ⟨_, ht.sub (((logTime_derivative (show t < T from htT)).sqrt hp.ne').const_mul
      (2*b)), ?_⟩
    rw [sub_nonpos, show 2*b*(1/(T-t)/(2*√(logTime T t))) = b/((T-t)*√(logTime T t)) by
      field_simp]
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact hh
  obtain ⟨C,hC⟩ := terminal_cap hg
  obtain ⟨a,ha,hac⟩ := exists_between (mul_lt_mul_of_pos_left hb (by norm_num : (0:ℝ)<2))
  apply hq a hac
  have hh := (tendsto_sqrt_atTop.comp (logTime_tendsto T)).eventually
    (eventually_ge_atTop (C/(a-2*b)))
  filter_upwards [hC,hh] with t ht h
  unfold G at ht
  change C/(a-2*b) ≤ √(logTime T t) at h
  linarith only [ht,(div_le_iff₀ (sub_pos.mpr ha)).mp h]


private theorem envelope_budget {h u w d y : ℝ}
    (hr : 0 < r) (hk : 0 < k) (hu : 0 < u) (hh : 0 < h) (hw : 0 < w)
    (hd : 2*d + r*w/h ≤ k*y + D*w/u^2) :
    ((2*d*u-(2*h+2*D)*(w/(2*u)))/u^2)/k ≤ y/u - 2*√r/k * (w/u^2) := by
  have he := budget (b := 0) (q := 0) hr hk hu hh hw hd (by simp)
  simp only [mul_zero,sub_zero,zero_div] at he
  rw [div_le_iff₀ hk]
  exact le_trans (le_of_eq (by field_simp; ring))
    (add_le_of_nonpos_left he)

/-- A nonnegative comparison quantity for weighted time integrals.
Its derivative is bounded by the difference of the actual critical
norm density and the explicit logarithmic lower bound density. -/
theorem terminal_envelope (hr : 0 < r) (hk : 0 < k) (hD : 0 ≤ D)
    (hd : ∀ᶠ t in 𝓝[<] T, 0 < H t ∧
      ∃ d, HasDerivAt H d t ∧ HasDerivAt Q (Y t) t ∧
        2*d + r*(1/(T-t))/H t ≤ k*Y t + D*(1/(T-t))/logTime T t) :
    ∃ g : ℝ → ℝ, ∀ᶠ t in 𝓝[<] T, 0 ≤ g t ∧ ∃ d, HasDerivAt g d t ∧
      d ≤ Y t / √(logTime T t) - 2*√r/k * ((1/(T-t))/logTime T t) := by
  refine ⟨fun t => (2*H t+2*D)/√(logTime T t)/k,?_⟩
  filter_upwards [hd,(logTime_tendsto T).eventually_gt_atTop 0,
    self_mem_nhdsWithin] with t ht hp htT
  obtain ⟨hh,d,hH,_,hb⟩ := ht
  have ha := logTime_derivative (show t < T from htT)
  have hs := sqrt_pos.2 hp
  have hd' := (((hH.const_mul 2).add_const (2*D)).div
    (ha.sqrt hp.ne') hs.ne').div_const k
  refine ⟨by positivity,_,hd',?_⟩
  have he := envelope_budget (D := D) (d := d) (y := Y t) hr hk hs hh
    (one_div_pos.mpr (sub_pos.mpr (show t < T from htT)))
    (by rw [sq_sqrt hp.le]; exact hb)
  simpa only [Pi.add_apply,Pi.mul_apply,sq_sqrt hp.le] using he

end GsqgSingular.SharpTrain
