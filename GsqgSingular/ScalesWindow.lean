/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.ScalesUniform

@[expose] public section

/-!
# Summing contributions before the terminal time

At a positive distance from the endpoint, only finitely many layers can
lie in their activation window. The constants are the same for arbitrary
finite sets of layers and for a convergent series.
-/

noncomputable section

open Filter
open scoped Topology
namespace GsqgSingular.Scales

variable {b c A K τ : ℝ} {j : ℕ} {f : ℕ → ℝ}

theorem window_antitone {m : ℝ} (hb : max 1 m ≤ b) : Antitone (window b m) := by
  have hb' : 0 < b := zero_lt_one.trans_le ((le_max_left _ _).trans hb)
  refine antitone_nat_of_succ_le fun i => ?_
  exact (window_step (hb.trans (log_L_ge_base hb' i))).trans
    (mul_le_of_le_one_left (window_pos _ _ _).le (Real.exp_le_one_iff.mpr (by norm_num)))

theorem eventually_before_window (hb : 0 < b) (hτ : 0 < τ) (m A : ℝ) :
    ∀ᶠ i in atTop, A * window b m i ≤ τ := by
  have h := (tendsto_window hb m).const_mul A
  rw [mul_zero] at h
  exact (h.eventually (gt_mem_nhds hτ)).mono fun _ h' => le_of_lt h'

theorem summable_before_window (hb : 0 < b) (hc : 0 < c) (hτ : 0 < τ)
    (h : ∀ i, A * window b 40 i ≤ τ →
      |f i| ≤ K * (H b (i+1) * Real.exp (-c * L b i))) :
    Summable f := by
  refine ((summable_window_tail hb hc).mul_left K).of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_before_window hb hτ 40 A] with i hi
  exact h i hi

/-- A cutoff at j leaves exactly the first j child heights in the head. -/
theorem window_sum (hb : 40 ≤ b) (hc : 0 < c) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hj : A * window b 40 j ≤ τ)
    (hu : ∀ i, |f i| ≤ K * H b (i+1))
    (hv : ∀ i, A * window b 40 i ≤ τ →
      |f i| ≤ K * (H b (i+1) * Real.exp (-c * L b i))) :
    Summable (fun i => |f i|) ∧
      ∑' i, |f i| ≤ K * (2 + ∑' i, H b (i+1) * Real.exp (-c * L b i)) * H b j := by
  have h₁ : 1 ≤ b := (by norm_num : (1:ℝ) ≤ 40).trans hb
  have h₂ : max 1 (40:ℝ) ≤ b := max_le h₁ hb
  let g (i : ℕ) := H b (i+1) * Real.exp (-c * L b i)
  have hg : Summable g := summable_window_tail (zero_lt_one.trans_le h₁) hc
  have hg₀ (i) : 0 ≤ g i := (mul_pos (H_pos _ _) (Real.exp_pos _)).le
  have ht (i) (hi : j ≤ i) : |f i| ≤ K * g i :=
    hv i ((mul_le_mul_of_nonneg_left (window_antitone h₂ hi) hA).trans hj)
  have hs : Summable (fun i => |f i|) := by
    refine (hg.mul_left K).of_norm_bounded_eventually_nat ?_
    filter_upwards [eventually_ge_atTop j] with i hi
    rw [Real.norm_eq_abs, abs_abs]
    exact ht i hi
  refine ⟨hs, ?_⟩
  have he : ∑ i ∈ Finset.range j, |f i| ≤ K * (2 * H b j) := by
    refine (Finset.sum_le_sum (fun i _ => hu i)).trans ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hK
    have hx := H_sum_le h₁ j
    rw [Finset.sum_range_succ'] at hx
    linarith only [hx, H_pos b 0]
  have he' : ∑' k, |f (k+j)| ≤ K * (∑' i, g i) := by
    refine (((summable_nat_add_iff j).mpr hs).tsum_le_tsum
      (fun k => ht _ (Nat.le_add_left j k)) (((summable_nat_add_iff j).mpr hg).mul_left K)).trans ?_
    rw [tsum_mul_left]
    apply mul_le_mul_of_nonneg_left _ hK
    exact (le_add_of_nonneg_left (Finset.sum_nonneg (s := Finset.range j)
      (fun i _ => hg₀ i))).trans_eq (hg.sum_add_tsum_nat_add j)
  rw [← hs.sum_add_tsum_nat_add j]
  refine (add_le_add he he').trans ?_
  have hg' : 0 ≤ ∑' i, g i := tsum_nonneg hg₀
  have hm := le_mul_of_one_le_right (mul_nonneg hK hg') (one_le_H b j)
  change K * (2 * H b j) + K * (∑' i, g i) ≤ K * (2 + ∑' i, g i) * H b j
  linarith only [hm]

/-- All input bounds for a finite sum need only hold on its own index set. -/
theorem finite_window_sum (hb : 40 ≤ b) (hc : 0 < c) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hj : A * window b 40 j ≤ τ) (s : Finset ℕ)
    (hu : ∀ i ∈ s, |f i| ≤ K * H b (i+1))
    (hv : ∀ i ∈ s, A * window b 40 i ≤ τ →
      |f i| ≤ K * (H b (i+1) * Real.exp (-c * L b i))) :
    ∑ i ∈ s, |f i| ≤ K * (2 + ∑' i, H b (i+1) * Real.exp (-c * L b i)) * H b j := by
  let g (i : ℕ) := if i ∈ s then f i else 0
  have hu' (i) : |g i| ≤ K * H b (i+1) := by
    by_cases h : i ∈ s
    · simpa only [g, ite_eq_left h] using hu i h
    · simp only [g, ite_eq_right h, abs_zero]
      exact mul_nonneg hK (H_pos _ _).le
  have hv' (i) (hi : A * window b 40 i ≤ τ) :
      |g i| ≤ K * (H b (i+1) * Real.exp (-c * L b i)) := by
    by_cases h : i ∈ s
    · simpa only [g, ite_eq_left h] using hv i h hi
    · simp only [g, ite_eq_right h, abs_zero]
      exact mul_nonneg hK (mul_nonneg (H_pos _ _).le (Real.exp_pos _).le)
  obtain ⟨hs, ht⟩ := window_sum hb hc hA hK hj hu' hv'
  refine le_trans ?_ ((hs.sum_le_tsum s (fun _ _ => abs_nonneg _)).trans ht)
  exact Finset.sum_le_sum fun i hi => by simp [g, hi]

end GsqgSingular.Scales
