/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.ScalesWindow
public import Mathlib.Order.LiminfLimsup

@[expose] public section

/-!
# Exact logarithmic orders for an activated series

This is a scalar theorem about positive series. The argument needs no
continuity or monotonicity of the individual terms in the remaining
time. All lower and upper window hypotheses are local at the endpoint.
-/

noncomputable section

open Filter Set
open scoped Topology
namespace GsqgSingular.Scales

variable {b A C κ τ : ℝ} {N : ℕ} {Z : ℝ → ℝ}

/-- For positive remaining times, a crossing exists after any fixed
starting index. No global monotonicity is needed for this selection. -/
theorem window_crossing {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 0))
    (ht : 0 < τ) (hs : τ < x N) :
    ∃ i, N ≤ i ∧ x (i+1) ≤ τ ∧ τ ≤ x i := by
  have hex : ∃ k : ℕ, x (N+k+1) ≤ τ := by
    obtain ⟨k, hk⟩ := eventually_atTop.mp (hx.eventually (gt_mem_nhds ht))
    exact ⟨k, le_of_lt (hk _ ((Nat.le_add_left k N).trans (Nat.le_succ _)))⟩
  refine ⟨N + Nat.find hex, Nat.le_add_right _ _, Nat.find_spec hex, ?_⟩
  cases h : Nat.find hex with
  | zero => exact hs.le
  | succ k =>
    have hk : k < Nat.find hex := by rw [h]; exact Nat.lt_succ_self k
    exact le_of_lt (lt_of_not_ge (Nat.find_min hex hk))

private theorem small_time (hA : 0 < A) : ∀ᶠ t in 𝓝[>] (0:ℝ), t < A :=
  (gt_mem_nhds hA : ∀ᶠ t in 𝓝 (0:ℝ), t < A).filter_mono nhdsWithin_le_nhds

private theorem positive_time : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t :=
  eventually_mem_nhdsWithin

private theorem log_inv_pos (ht : 0 < τ) (hs : τ < 1) : 0 < Real.log τ⁻¹ := by
  rw [Real.log_inv]
  exact neg_pos.mpr (Real.log_neg ht hs)

theorem tendsto_scaled_window (hb : 0 < b) (hA : 0 < A) (m : ℝ) :
    Tendsto (fun i => A * window b m i) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun i =>
    mul_pos hA (window_pos b m i)⟩
  simpa only [mul_zero] using (tendsto_window hb m).const_mul A

private theorem sample_order {S : ℕ → ℝ} {r : ℝ}
    (hb : 0 < b) (hA : 0 < A) (hC : 0 < C) (m : ℝ)
    (hp : ∀ i, 0 < S i)
    (hr : Tendsto (fun i => Real.log (S i) / Real.log (H b i)) atTop (𝓝 r)) :
    Tendsto (fun i => Real.log (C * S i) / Real.log ((A * window b m i)⁻¹)) atTop (𝓝 r) := by
  have h₁ : Tendsto (fun i => Real.log C / Real.log (H b i)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_log_H hb)
  have h₂ := (h₁.add hr).div (tendsto_log_window_ratio hb hA m) one_ne_zero
  rw [zero_add, div_one] at h₂
  refine h₂.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with i hi
  change (Real.log C / Real.log (H b i) + Real.log (S i) / Real.log (H b i)) /
    (Real.log ((A * window b m i)⁻¹) / Real.log (H b i)) = _
  rw [← add_div, div_div_div_cancel_right₀ (log_H_pos hb hi).ne',
    Real.log_mul hC.ne' (hp i).ne']

/-- The lower window alone forces a rate strictly faster than 1/t. -/
theorem strong_order (hb : 0 < b) (hk : 0 < κ)
    (hl : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i ≥ N, t ≤ window b 39 i → κ * H b (i+1) ≤ Z t) :
    Tendsto (fun t => t * Z t) (𝓝[>] (0:ℝ)) atTop := by
  refine tendsto_atTop.2 fun B => ?_
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (((tendsto_window_mul_H hb (by norm_num : (0:ℝ) < 39)).const_mul_atTop hk).eventually_ge_atTop B)
  filter_upwards [hl, positive_time, small_time (window_pos b 39 (max N M))]
    with t h ht hsmall
  obtain ⟨i, hi, hu, hd⟩ := window_crossing (tendsto_window hb 39) ht hsmall
  refine (hM (i+1) (((le_max_right N M).trans hi).trans (Nat.le_succ _))).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul hu (h i ((le_max_left N M).trans hi) hd)
    (mul_pos hk (H_pos _ _)).le ht.le

/-- The ratio used to measure growth as the remaining time tends to zero. -/
def orderRatio (Z : ℝ → ℝ) (t : ℝ) := Real.log (Z t) / Real.log t⁻¹

private theorem eventual_order_lower
    (h : Tendsto (fun t => t * Z t) (𝓝[>] (0:ℝ)) atTop) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < Z t ∧ 1 ≤ orderRatio Z t := by
  filter_upwards [positive_time, small_time zero_lt_one, h.eventually_ge_atTop 1] with t ht hs h₁
  have hi := (inv_le_iff_one_le_mul₀' ht).mpr h₁
  refine ⟨(inv_pos.mpr ht).trans_le hi, ?_⟩
  rw [orderRatio, le_div_iff₀ (log_inv_pos ht hs), one_mul]
  exact Real.log_le_log (inv_pos.mpr ht) hi

private theorem upper_order (hb : 0 < b) (hA : 0 < A) (hC : 0 < C)
    (hz : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < Z t)
    (hu : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i ≥ N, A * window b 40 i ≤ t → Z t ≤ C * H b i)
    {r : ℝ} (hr : 25/16 < r) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), orderRatio Z t ≤ r := by
  have hw := tendsto_scaled_window hb hA 40
  have hs := sample_order (S := fun i => H b (i+1)) hb hA hC 40
    (fun _ => H_pos _ _) (tendsto_log_H_ratio hb)
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((hs.eventually (gt_mem_nhds hr)).and (hw.eventually (small_time zero_lt_one)))
  have h₀ := mul_pos hA (window_pos b 40 (max N M))
  filter_upwards [hu, hz, positive_time, small_time zero_lt_one, small_time h₀]
    with t h hzt ht ht' hm
  obtain ⟨i, hi, hlow, hhigh⟩ := window_crossing
    ((tendsto_nhdsWithin_iff.mp hw).1) ht hm
  obtain ⟨hs₁, hs₂⟩ := hM i ((le_max_right N M).trans hi)
  have hw₀ := mul_pos hA (window_pos b 40 i)
  have hlog : Real.log ((A * window b 40 i)⁻¹) ≤ Real.log t⁻¹ := by
    rw [Real.log_inv, Real.log_inv]
    exact neg_le_neg (Real.log_le_log ht hhigh)
  rw [orderRatio, div_le_iff₀ (log_inv_pos ht ht')]
  refine (Real.log_le_log hzt (h _ (((le_max_left N M).trans hi).trans
    (Nat.le_succ _)) hlow)).trans ?_
  exact ((div_lt_iff₀ (log_inv_pos hw₀ hs₂)).mp hs₁).le.trans
    (mul_le_mul_of_nonneg_left hlog (le_trans (by norm_num) hr.le))

private theorem liminf_order (hb : 0 < b) (hA : 0 < A) (hC : 0 < C)
    (hz : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < Z t ∧ 1 ≤ orderRatio Z t)
    (hu : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i ≥ N, A * window b 40 i ≤ t → Z t ≤ C * H b i) :
    liminf (orderRatio Z) (𝓝[>] (0:ℝ)) = 1 := by
  have hw := tendsto_scaled_window hb hA 40
  have hr : Tendsto (fun i => Real.log (H b i) / Real.log (H b i)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with i hi
    exact (div_self (log_H_pos hb hi).ne').symm
  have hs := sample_order hb hA hC 40 (H_pos b) hr
  let S := {r : ℝ | ∀ᶠ t in 𝓝[>] (0:ℝ), r ≤ orderRatio Z t}
  have h₁ : 1 ∈ S := hz.mono fun _ h => h.2
  have h₂ : ∀ r ∈ S, r ≤ 1 := by
    intro r h
    change ∀ᶠ t in 𝓝[>] (0:ℝ), r ≤ orderRatio Z t at h
    refine ge_of_tendsto hs ?_
    filter_upwards [hw.eventually h, hw.eventually hu, hw.eventually hz, eventually_ge_atTop N,
      hw.eventually (small_time zero_lt_one)] with i hi hiu hiz hn hi'
    exact hi.trans (div_le_div_of_nonneg_right (Real.log_le_log hiz.1 (hiu i hn le_rfl))
      (log_inv_pos (mul_pos hA (window_pos _ _ _)) hi').le)
  rw [liminf_eq]
  exact le_antisymm (csSup_le (show S.Nonempty from ⟨1, h₁⟩) h₂) (le_csSup ⟨1, h₂⟩ h₁)

private theorem limsup_order (hb : 0 < b) (hA : 0 < A) (hC : 0 < C) (hk : 0 < κ)
    (hz : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < Z t)
    (hl : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i ≥ N, t ≤ window b 39 i → κ * H b (i+1) ≤ Z t)
    (hu : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i ≥ N, A * window b 40 i ≤ t → Z t ≤ C * H b i) :
    limsup (orderRatio Z) (𝓝[>] (0:ℝ)) = 25/16 := by
  have hw := tendsto_scaled_window hb zero_lt_one 39
  have hs := sample_order (S := fun i => H b (i+1)) hb zero_lt_one hk 39
    (fun _ => H_pos _ _) (tendsto_log_H_ratio hb)
  let S := {r : ℝ | ∀ᶠ t in 𝓝[>] (0:ℝ), orderRatio Z t ≤ r}
  have h₁ : ∀ r > 25/16, r ∈ S := fun _ hr => upper_order hb hA hC hz hu hr
  have h₂ : ∀ r ∈ S, 25/16 ≤ r := by
    intro r h
    change ∀ᶠ t in 𝓝[>] (0:ℝ), orderRatio Z t ≤ r at h
    refine le_of_tendsto hs ?_
    filter_upwards [hw.eventually h, hw.eventually hl, eventually_ge_atTop N,
      hw.eventually (small_time zero_lt_one)] with i hi hil hn hi'
    exact (div_le_div_of_nonneg_right (Real.log_le_log (mul_pos hk (H_pos _ _))
      (hil i hn (le_of_eq (one_mul _)))) (log_inv_pos
        (mul_pos zero_lt_one (window_pos _ _ _)) hi').le).trans hi
  rw [limsup_eq]
  refine le_antisymm ?_ (le_csInf (show S.Nonempty from ⟨2, h₁ 2 (by norm_num)⟩) h₂)
  change sInf S ≤ 25/16
  by_contra! hbad
  obtain ⟨d, hd, hd'⟩ := exists_between hbad
  exact (not_lt_of_ge (csInf_le (show BddBelow S from ⟨25/16,h₂⟩) (h₁ d hd))) hd'

/-- Consequences of the two windows for a scalar quantity Z. -/
theorem order_from_windows (hb : 0 < b) (hA : 0 < A) (hC : 0 < C) (hk : 0 < κ)
    (hl : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i ≥ N, t ≤ window b 39 i → κ * H b (i+1) ≤ Z t)
    (hu : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i ≥ N, A * window b 40 i ≤ t → Z t ≤ C * H b i) :
    Tendsto (fun t => t * Z t) (𝓝[>] (0:ℝ)) atTop ∧
    liminf (orderRatio Z) (𝓝[>] (0:ℝ)) = 1 ∧
    limsup (orderRatio Z) (𝓝[>] (0:ℝ)) = 25/16 := by
  have hs := strong_order hb hk hl
  have hz := eventual_order_lower hs
  exact ⟨hs, liminf_order hb hA hC hz hu,
    limsup_order hb hA hC hk (hz.mono fun _ h => h.1) hl hu⟩

/-- A bounded first layer and a positive series with activation windows.
The first N summands may disobey both window estimates. The hypotheses
are imposed only for sufficiently small positive remaining time.
Absolute convergence on that interval is part of the conclusion. -/
theorem series_order {f : ℝ → ℕ → ℝ} {z : ℝ → ℝ} {c K : ℝ}
    (hb : 40 ≤ b) (hc : 0 < c) (hA : 0 < A) (hK : 0 < K) (hk : 0 < κ)
    (hbase : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ z t ∧ z t ≤ K)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, 0 ≤ f t i ∧ f t i ≤ K * H b (i+1) ∧
      (N ≤ i → t ≤ window b 39 i → κ * H b (i+1) ≤ f t i) ∧
      (N ≤ i → A * window b 40 i ≤ t →
        f t i ≤ K * (H b (i+1) * Real.exp (-c * L b i)))) :
    (∀ᶠ t in 𝓝[>] (0:ℝ), Summable (f t)) ∧
    Tendsto (fun t => t * (z t + ∑' i, f t i)) (𝓝[>] (0:ℝ)) atTop ∧
    liminf (orderRatio (fun t => z t + ∑' i, f t i)) (𝓝[>] (0:ℝ)) = 1 ∧
    limsup (orderRatio (fun t => z t + ∑' i, f t i)) (𝓝[>] (0:ℝ)) = 25/16 := by
  have hb' : 0 < b := lt_of_lt_of_le (by norm_num) hb
  have hwin : Antitone (window b 40) :=
    window_antitone (max_le ((by norm_num : (1:ℝ) ≤ 40).trans hb) hb)
  let W := ∑' i, H b (i+1) * Real.exp (-c * L b i)
  have hw : 0 ≤ W := tsum_nonneg fun _ => (mul_pos (H_pos _ _) (Real.exp_pos _)).le
  let B := K + K * (2 + W)
  have hB : 0 < B := add_pos hK (mul_pos hK (add_pos_of_pos_of_nonneg (by norm_num) hw))
  let F (t : ℝ) := z t + ∑' i, f t i
  have hz : ∀ᶠ t in 𝓝[>] (0:ℝ), Summable (f t) ∧
      (∀ j ≥ N, t ≤ window b 39 j → κ * H b (j+1) ≤ F t) ∧
      (∀ j ≥ N, A * window b 40 j ≤ t → F t ≤ B * H b j) := by
    filter_upwards [hbase, h, positive_time, small_time (mul_pos hA (window_pos b 40 N))]
      with t ht hf hpos hsmall
    have hu (i) : |f t i| ≤ K * H b (i+1) := by
      rw [abs_of_nonneg (hf i).1]
      exact (hf i).2.1
    have hv (i) (hi : A * window b 40 i ≤ t) :
        |f t i| ≤ K * (H b (i+1) * Real.exp (-c * L b i)) := by
      have hN : N ≤ i := by
        by_contra! hlt
        exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left (hwin hlt.le) hA.le).trans hi)) hsmall
      rw [abs_of_nonneg (hf i).1]
      exact (hf i).2.2.2 hN hi
    have hs := summable_before_window hb' hc hpos hv
    refine ⟨hs, ?_, ?_⟩
    · intro j hj hj'
      exact ((hf j).2.2.1 hj hj').trans
        ((hs.le_tsum j (fun i _ => (hf i).1)).trans (le_add_of_nonneg_left ht.1))
    · intro j _ hj
      obtain ⟨ha, hsum⟩ := window_sum hb hc hA.le hK.le hj hu hv
      unfold F B
      rw [add_mul]
      exact add_le_add (ht.2.trans (le_mul_of_one_le_right hK.le (one_le_H b j)))
        ((hs.tsum_le_tsum (fun _ => le_abs_self _) ha).trans hsum)
  exact ⟨hz.mono fun _ ht => ht.1, order_from_windows (Z := F) hb' hA hB hk
    (hz.mono fun _ ht => ht.2.1) (hz.mono fun _ ht => ht.2.2)⟩

/-- For a triangular array only the total sums need converge at each
fixed positive remaining time. The entries themselves may depend on
the truncation. The number of child entries can be any divergent sequence. -/
theorem array_order {r : ℕ → ℕ} {f : ℕ → ℝ → ℕ → ℝ} {z : ℕ → ℝ → ℝ} {c K : ℝ}
    (hb : 40 ≤ b) (hc : 0 < c) (hA : 0 < A) (hK : 0 < K) (hk : 0 < κ)
    (hr : Tendsto r atTop atTop)
    (hlim : ∀ᶠ t in 𝓝[>] (0:ℝ),
      Tendsto (fun n => z n t + ∑ i ∈ Finset.range (r n), f n t i) atTop (𝓝 (Z t)))
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, 0 ≤ z n t ∧ z n t ≤ K ∧
      ∀ i ∈ Finset.range (r n), 0 ≤ f n t i ∧ f n t i ≤ K * H b (i+1) ∧
      (N ≤ i → t ≤ window b 39 i → κ * H b (i+1) ≤ f n t i) ∧
      (N ≤ i → A * window b 40 i ≤ t →
        f n t i ≤ K * (H b (i+1) * Real.exp (-c * L b i)))) :
    Tendsto (fun t => t * Z t) (𝓝[>] (0:ℝ)) atTop ∧
    liminf (orderRatio Z) (𝓝[>] (0:ℝ)) = 1 ∧
    limsup (orderRatio Z) (𝓝[>] (0:ℝ)) = 25/16 := by
  have hb' : 0 < b := lt_of_lt_of_le (by norm_num) hb
  have hwin : Antitone (window b 40) :=
    window_antitone (max_le ((by norm_num : (1:ℝ) ≤ 40).trans hb) hb)
  let W := ∑' i, H b (i+1) * Real.exp (-c * L b i)
  have hw : 0 ≤ W := tsum_nonneg fun _ => (mul_pos (H_pos _ _) (Real.exp_pos _)).le
  let B := K + K * (2 + W)
  have hB : 0 < B := add_pos hK (mul_pos hK (add_pos_of_pos_of_nonneg (by norm_num) hw))
  refine order_from_windows (N := N) hb' hA hB hk ?_ ?_
  · filter_upwards [hlim, h] with t ht he
    intro j hj hj'
    refine ge_of_tendsto ht ?_
    filter_upwards [he, hr.eventually (eventually_gt_atTop j)] with n hn hn'
    have hjr : j ∈ Finset.range (r n) := Finset.mem_range.mpr hn'
    exact ((hn.2.2 j hjr).2.2.1 hj hj').trans
      ((Finset.single_le_sum (f := f n t) (fun i hi => (hn.2.2 i hi).1) hjr).trans
        (le_add_of_nonneg_left hn.1))
  · filter_upwards [hlim, h, small_time (mul_pos hA (window_pos b 40 N))] with t ht he hsmall
    intro j _ hj
    refine le_of_tendsto ht ?_
    filter_upwards [he] with n hn
    have hu (i) (hi : i ∈ Finset.range (r n)) : |f n t i| ≤ K * H b (i+1) := by
      rw [abs_of_nonneg (hn.2.2 i hi).1]
      exact (hn.2.2 i hi).2.1
    have hv (i) (hi : i ∈ Finset.range (r n)) (ht' : A * window b 40 i ≤ t) :
        |f n t i| ≤ K * (H b (i+1) * Real.exp (-c * L b i)) := by
      have hN : N ≤ i := by
        by_contra! hlt
        exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left (hwin hlt.le) hA.le).trans ht')) hsmall
      rw [abs_of_nonneg (hn.2.2 i hi).1]
      exact (hn.2.2 i hi).2.2.2 hN ht'
    have hsum := finite_window_sum hb hc hA.le hK.le hj (Finset.range (r n)) hu hv
    unfold B
    rw [add_mul]
    exact add_le_add (hn.2.1.trans (le_mul_of_one_le_right hK.le (one_le_H b j)))
      ((Finset.sum_le_sum (s := Finset.range (r n)) (fun i _ => le_abs_self (f n t i))).trans hsum)

end GsqgSingular.Scales
