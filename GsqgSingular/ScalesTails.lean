/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.ScalesSummable

@[expose] public section

/-!
# Uniform control of tails

The terminal circulation estimate requires the entire tail to be small
relative to a shrinking radius. The weighted series below gives this
conclusion uniformly over all finite truncations.
-/

noncomputable section

open Filter
open scoped Topology
namespace GsqgSingular.Scales

variable {b c D : ℝ} {f u : ℕ → ℝ}

theorem weighted_tail (hu : Monotone u) (hu₀ : ∀ i, 0 ≤ u i)
    (hf : Summable f) (hf₀ : ∀ i, 0 ≤ f i) (hs : Summable (fun i => u i * f i)) :
    Tendsto (fun i => u i * ∑' k, f (k+i)) atTop (𝓝 0) := by
  refine squeeze_zero (fun i => mul_nonneg (hu₀ i) (tsum_nonneg fun _ => hf₀ _))
    ?_ (tendsto_sum_nat_add (fun i => u i * f i))
  intro i
  rw [← tsum_mul_left]
  exact (((summable_nat_add_iff i).mpr hf).mul_left _).tsum_le_tsum
    (fun k => mul_le_mul_of_nonneg_right (hu (Nat.le_add_left i k)) (hf₀ _))
    ((summable_nat_add_iff i).mpr hs)

theorem uniform_finite_tail (hu : ∀ i, 0 ≤ u i) (hf : Summable f)
    (hf₀ : ∀ i, 0 ≤ f i) (ht : Tendsto (fun i => u i * ∑' k, f (k+i)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ s : Finset ℕ, u i * ∑ k ∈ s, f (k+i) < ε := by
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with i hi
  intro s
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (((summable_nat_add_iff i).mpr hf).sum_le_tsum s (fun _ _ => hf₀ _)) (hu _)) hi

theorem Subexponential.weighted_parent (hf : Subexponential b (5/4) f)
    (hb : 0 < b) (hc : 0 < c) (D : ℝ) :
    Summable (fun i => Real.exp (D * L b i) * (f i * Real.exp (-c * L b (i+1)))) := by
  have he : Subexponential b (5/4) (fun i => Real.exp (D * L b i)) := by
    simpa only [Real.rpow_one] using
      Subexponential.exp_power hb (by norm_num : (1:ℝ) < 5/4) D
  simpa only [← L_succ, mul_assoc] using
    (he.mul hf).summable hb (by norm_num) hc

theorem Subexponential.tendsto_parent_tail (hf : Subexponential b (5/4) f)
    (hb : 0 < b) (hc : 0 < c) (hD : 0 ≤ D) :
    Tendsto (fun i => Real.exp (D * L b i) *
      ∑' k, f (k+i) * Real.exp (-c * L b (k+i+1))) atTop (𝓝 0) := by
  refine weighted_tail (fun _ _ hij => Real.exp_monotone (mul_le_mul_of_nonneg_left
    ((L_strictMono hb).monotone hij) hD)) (fun _ => (Real.exp_pos _).le) ?_
      (fun _ => mul_nonneg (hf.1 _).le (Real.exp_pos _).le) (hf.weighted_parent hb hc D)
  simpa only [← L_succ] using hf.summable hb (by norm_num) hc

/-- The radius of layer i+1 can be as small as a constant times exp(−D Lᵢ).
The velocity tail starts at layer i+2. -/
theorem tendsto_velocity_tail (hb : 0 < b) (hc : 0 < c) (hD : 0 ≤ D) (C : ℝ) :
    Tendsto (fun i => Real.exp (D * L b i) *
      ∑' k, Q b (k+i+2) ^ C * H b (k+i+2) * Real.exp (-c * L b (k+i+1)))
      atTop (𝓝 0) := by
  have hp : (0:ℝ) < 5/4 := by norm_num
  exact (((Subexponential.scale_Q hb hp 2).rpow C).mul
    (Subexponential.scale_H hb hp 2)).tendsto_parent_tail hb hc hD

theorem velocity_tail_uniform (hb : 0 < b) (hc : 0 < c) (hD : 0 ≤ D)
    (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ s : Finset ℕ, Real.exp (D * L b i) *
      ∑ k ∈ s, Q b (k+i+2) ^ C * H b (k+i+2) * Real.exp (-c * L b (k+i+1)) < ε := by
  let g (i : ℕ) := Q b (i+2) ^ C * H b (i+2) * Real.exp (-c * L b (i+1))
  have hs : Summable g := (summable_nat_add_iff 1).mpr (summable_velocity_tail hb hc C)
  refine uniform_finite_tail (u := fun i => Real.exp (D * L b i))
    (fun _ => (Real.exp_pos _).le) hs ?_ (tendsto_velocity_tail hb hc hD C) hε
  exact fun _ => (mul_pos (mul_pos (Real.rpow_pos_of_pos (Q_pos _ _) _)
    (H_pos _ _)) (Real.exp_pos _)).le

end GsqgSingular.Scales
