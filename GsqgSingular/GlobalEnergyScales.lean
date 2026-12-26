/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.GlobalEnergyFinitePiece
public import GsqgSingular.Scales

@[expose] public section

/-!
# Scale arithmetic for the global error estimate

The operator bound, the exterior bound and the bound on the logarithmic
width derivative cost one spare factor Q. The common time horizon
costs at most one more such factor. The constants do not depend on
the number of periods, jumps or active strips.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.GlobalEnergy
open Scales

variable {b β m c α D ν A B z : ℝ} {j : ℕ}

def prefactor (α D c : ℝ) : ℝ :=
  (indices 6).card * 128 * (c + 72 * Cut.constant α D) + 5 * c

theorem time_le_Q (hb : 40 ≤ b) (j : ℕ) : T b ≤ Q b j := by
  have hb' : 0 < b := by linarith
  refine le_trans ?_ ((Q_strictMono hb').monotone (Nat.zero_le j))
  rw [T, L_zero, Q_zero, ← Real.exp_natCast_mul, Real.exp_le_exp]
  push_cast
  nlinarith

theorem prefactor_le_Q (hb : 40 ≤ b) (hc : prefactor α D c ≤ b) (j : ℕ) :
    prefactor α D c ≤ Q b j := by
  have hb' : 0 < b := by linarith
  refine hc.trans (le_trans ?_ ((Q_strictMono hb').monotone (Nat.zero_le j)))
  rw [Q_zero]
  exact (show b ≤ b^2 + 1 by nlinarith).trans (Real.add_one_le_exp _)

/-- Growth can be bounded term-by-term by Q^(β+4), under the bounds
ν ≤ 4H, exterior margin and logarithmic width derivative ≤ cH, and
model derivatives ≤ Q^β. -/
theorem growth_scale (hα : 1 < α) (hb : 40 ≤ b)
    (hs : prefactor α D c ≤ b) (hc : 0 ≤ c) (hβ : 0 ≤ β)
    (hν : 0 ≤ ν) (hν' : ν ≤ 4 * H b j)
    (hA : A ≤ c * H b j) (hz : |z| ≤ c * H b j) (hB : B ≤ Q b j ^ β) :
    growth ν (Cut.constant α D) A 16 B + 5 * |z| ≤ Q b j ^ (β+4) := by
  have hH := (H_pos b j).le
  have hQ := Q_pos b j
  have hC : 0 ≤ Cut.constant α D :=
    zero_le_two.trans ((opConstant_ge hα).trans (le_max_left _ _))
  have hy := Real.one_le_rpow (one_le_Q b j) hβ
  have h₁ : 16 + 2 * B ≤ 18 * Q b j ^ β := by linarith
  have h₂ : ν * Cut.constant α D * (16 + 2 * B) ≤
      4 * H b j * Cut.constant α D * (18 * Q b j ^ β) :=
    (mul_le_mul_of_nonneg_left h₁ (mul_nonneg hν hC)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hν' hC) (by positivity))
  have h₃ := le_mul_of_one_le_right (mul_nonneg hc hH) hy
  calc
    _ ≤ growth (4 * H b j) (Cut.constant α D) (c * H b j * Q b j ^ β)
        (16 * Q b j ^ β) (Q b j ^ β) + 5 * (c * H b j * Q b j ^ β) := by
      unfold growth
      refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add (hA.trans h₃) ?_) (by norm_num)) (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left (hz.trans h₃) (by norm_num))
      exact h₂.trans_eq (by ring)
    _ = prefactor α D c * H b j * Q b j ^ β := by unfold growth prefactor; ring
    _ ≤ Q b j * Q b j ^ 3 * Q b j ^ β :=
      mul_le_mul_of_nonneg_right (mul_le_mul (prefactor_le_Q hb hs j)
        (H_le_Q_cube b j) hH hQ.le) (by positivity)
    _ = _ := by
      rw [Real.rpow_add hQ, show (4:ℝ) = ↑(4:ℕ) by norm_num, Real.rpow_natCast]
      ring

theorem total_growth (hb : 40 ≤ b) (hm : β+5 ≤ m) (j : ℕ)
    {N : ℕ} {s : ℕ → ℝ} (ht : ∑ i ∈ Finset.range N, s i ≤ T b) :
    ∑ i ∈ Finset.range N, Q b j ^ (β+4) * s i ≤ 10 * Q b j ^ m := by
  have hq := Q_pos b j
  rw [← Finset.mul_sum]
  calc
    _ ≤ Q b j ^ (β+4) * Q b j :=
      mul_le_mul_of_nonneg_left (ht.trans (time_le_Q hb j)) (by positivity)
    _ = Q b j ^ (β+5) := by
      rw [show β+5 = β+4+1 by ring, Real.rpow_add hq (β+4) 1, Real.rpow_one]
    _ ≤ Q b j ^ m := Real.rpow_le_rpow_of_exponent_le (one_le_Q _ _) hm
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num)

end GsqgSingular.GlobalEnergy
