/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.ScalesSummable
public import GsqgSingular.StripTimes

@[expose] public section

/-!
# Uniform majorants along one fixed cascade

Two bounds suffice. The coarse bound covers the finite initial range,
and the second bound covers the entire tail. The joint majorant is
independent of any auxiliary parameter in either bound.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open StripTimes Filter

theorem summable_inverse_q {b : ℝ} (hb : 0 < b) :
    Summable fun i : ℕ => (q (Scales.L b i))⁻¹ := by
  refine (summable_geometric_of_lt_one (Real.exp_pos (-(b^2/4))).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))).of_nonneg_of_le
      (fun _ => (inv_pos.mpr (q_pos _)).le) ?_
  intro i
  rw [q,nextScale,← Scales.L_succ,← Real.exp_neg,← Real.exp_natCast_mul,Real.exp_le_exp]
  have h₀ : b ≤ Real.log (Scales.L b (i+1)) := by
    rw [Scales.log_L]
    exact le_mul_of_one_le_left hb.le (one_le_pow₀ (by norm_num))
  have h₁ : (i:ℝ) * b / 4 ≤ Real.log (Scales.L b (i+1)) :=
    (Scales.log_L_linear hb i).trans (Real.log_le_log (Scales.L_pos _ _)
      ((Scales.L_strictMono hb).monotone (Nat.le_succ i)))
  have h₂ := mul_le_mul h₁ h₀ hb.le (hb.trans_le h₀).le
  linarith only [h₂]

theorem series_majorant {b : ℝ} (hb : 0 < b) (N M : ℕ) (σ : ℝ) :
    ∃ g : ℕ → ℝ, Summable g ∧ (∀ i, 0 ≤ g i) ∧
      ∀ i : ℕ, ∀ x : ℝ, x ≤ 1 →
        (M ≤ i+N → x ≤ q (Scales.L b (i+N)) ^ (-σ-1)) →
        q (Scales.L b (i+N)) ^ σ * x ≤ g i := by
  let g := fun i : ℕ => if M ≤ i+N then (q (Scales.L b (i+N)))⁻¹
    else q (Scales.L b (i+N)) ^ σ
  have h₀ (i : ℕ) : 0 ≤ g i := by
    unfold g
    split
    · exact (inv_pos.mpr (q_pos _)).le
    · exact (Real.rpow_pos_of_pos (q_pos _) _).le
  refine ⟨g,?_,h₀,?_⟩
  · refine ((summable_nat_add_iff N).mpr (summable_inverse_q hb)).of_norm_bounded_eventually_nat ?_
    filter_upwards [eventually_ge_atTop M] with i hi
    rw [Real.norm_of_nonneg (h₀ i)]
    unfold g
    rw [ite_eq_left (hi.trans (Nat.le_add_right i N))]
  intro i x hx h
  have hp := (Real.rpow_pos_of_pos (q_pos (Scales.L b (i+N))) σ).le
  unfold g
  split
  · rename_i hm
    refine (mul_le_mul_of_nonneg_left (h hm) hp).trans_eq ?_
    rw [← Real.rpow_add (q_pos _),show σ + (-σ-1) = -1 by ring,Real.rpow_neg_one]
  · exact mul_le_of_le_one_right hp hx

theorem uniform_cut_sum {X : ℕ → Type*} {y : (i : ℕ) → X i → ℝ} {g : ℕ → ℝ}
    (ht : Summable g) (h₀ : ∀ i, 0 ≤ g i) (h : ∀ i x, y i x ≤ g i) :
    ∀ δ > 0, ∀ᶠ k in atTop, ∀ F : Finset ℕ, ∀ x : ∀ i, X i,
      ∑ i ∈ F, y (i+k) (x (i+k)) < δ := by
  intro δ hδ
  filter_upwards [(tendsto_sum_nat_add g).eventually (gt_mem_nhds hδ)] with k hk F x
  refine lt_of_le_of_lt ((Finset.sum_le_sum (fun i _ => h (i+k) (x (i+k)))).trans ?_) hk
  exact ((summable_nat_add_iff k).mpr ht).sum_le_tsum F (fun i _ => h₀ (i+k))
end GsqgSingular.PacketBudget
