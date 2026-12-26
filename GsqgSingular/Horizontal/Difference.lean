/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.Total
public import GsqgSingular.PVCommutator

@[expose] public section

/-!
# Cost of one graph difference in the total-order norm

For short displacements both samples lie in the same closed component,
where the one-sided mean-value estimate applies. Long displacements can
cross the gap and cost only the supremum of the sampled coordinate.
-/

noncomputable section
open Set
namespace GsqgSingular.Horizontal
open VerticalJet

variable {E : Set ℝ} [CompactSpace E] {m j h : ℕ} {ε ω k y : ℝ} {z : Point}

theorem value_sub_le (u : Jet E m) (hj : j < m) {K : Set ℝ}
    (hK : K ⊆ E) (hc : IsCompact K) (hv : Convex ℝ K)
    {a b : ℝ} (ha : a ∈ K) (hb : b ∈ K) :
    ‖value j u a - value j u b‖ ≤ ‖component E m (j+1) u‖ * |a-b| := by
  rw [← Real.norm_eq_abs]
  exact hv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := value (j+1) u) (pair_component E m u hj K hK hc hv)
    (fun x _ => value_le (j+1) u x) hb ha

theorem short_sub_le (hε : ε ≤ 1/10) (u : Jet (domain ε) m) (hj : j < m)
    {a b : ℝ} (ha : a ∈ domain ε) (hb : b ∈ domain ε) (hd : |a-b| < 1) :
    ‖value j u a - value j u b‖ ≤ ‖component (domain ε) m (j+1) u‖ * |a-b| := by
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact value_sub_le u hj subset_union_left isCompact_Icc (convex_Icc _ _) ha hb
  · linarith only [ha.2, hb.1, (abs_lt.mp hd).1, hε]
  · linarith only [ha.1, hb.2, (abs_lt.mp hd).2, hε]
  · exact value_sub_le u hj subset_union_right isCompact_Icc (convex_Icc _ _) ha hb

/-- The free input can retain all remaining horizontal powers. -/
theorem delta_free (u : Jet E m) (j : ℕ) (ω k y : ℝ) (z : Point) :
    ‖value j u y - Complex.exp (Complex.I * (↑(-(ω * k * z.1)) : ℂ)) *
      value j u (y-z.2)‖ ≤ 2 * ‖component E m j u‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, two_mul]
  exact add_le_add (value_le _ _ _) (value_le _ _ _)

theorem delta_free_le_A (hω : 0 ≤ ω) (u : Jet E m) (hj : j+h ≤ m) (k y : ℝ) (z : Point) :
    P ω k ^ h * ‖value j u y - Complex.exp (Complex.I * (↑(-(ω * k * z.1)) : ℂ)) *
      value j u (y-z.2)‖ ≤ 2 * A ω k u := by
  refine (mul_le_mul_of_nonneg_left (delta_free u j ω k y z)
    (pow_nonneg (P_nonneg hω _) _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (component_le_A hω k u hj) (by norm_num)

private theorem phase_bound (hω : 0 ≤ ω) (k : ℝ) (z : Point) :
    ‖Complex.exp (Complex.I * (↑(-(ω * k * z.1)) : ℂ)) - 1‖ ≤ P ω k * PV.radius z := by
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_of_nonneg hω]
  have h₁ : |z.1| ≤ PV.radius z := by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le z).trans (PV.norm_le_radius _)
  exact mul_le_mul (le_add_of_nonneg_left zero_le_one) h₁ (abs_nonneg _) (P_nonneg hω _)

/-- Every input other than the free one can pay for a first difference
from one unused order. No vertical extension is used across the gap. -/
theorem delta_le_A (hε : ε ≤ 1/10) (hω : 0 ≤ ω) (u : Jet (domain ε) m)
    (hj : j+h+1 ≤ m) (hy : y ∈ domain ε) (hy' : y - z.2 ∈ domain ε) :
    P ω k ^ h * ‖value j u y - Complex.exp (Complex.I * (↑(-(ω * k * z.1)) : ℂ)) *
      value j u (y-z.2)‖ ≤ 2 * A ω k u * PV.radius z := by
  rcases le_or_gt 1 (PV.radius z) with hz | hz
  · exact (delta_free_le_A hω u (by omega : j+h ≤ m) k y z).trans
      (le_mul_of_one_le_right (mul_nonneg (by norm_num) (A_nonneg hω k u)) hz)
  have hv : |y-(y-z.2)| ≤ PV.radius z := by
    rw [sub_sub_cancel, ← Real.norm_eq_abs]
    exact (norm_snd_le z).trans (PV.norm_le_radius _)
  have hs := short_sub_le hε u (by omega : j < m) hy hy' (hv.trans_lt hz)
  let a := value j u y
  let b := value j u (y-z.2)
  let e := Complex.exp (Complex.I * (↑(-(ω * k * z.1)) : ℂ))
  have hp := pow_nonneg (P_nonneg hω k) h
  change P ω k ^ h * ‖a - e * b‖ ≤ _
  rw [show a - e * b = (a-b) - (e-1)*b by ring, two_mul, add_mul]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hp).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_left hs hp).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul (component_le_A hω k u (by omega : (j+1)+h ≤ m)) hv
      (abs_nonneg _) (A_nonneg hω k u)
  · rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (phase_bound hω k z)
      (norm_nonneg b)) hp).trans ?_
    rw [mul_right_comm (P ω k) (PV.radius z) ‖b‖, ← mul_assoc, ← mul_assoc, ← pow_succ]
    exact mul_le_mul_of_nonneg_right
      (value_le_A hω k u (by omega : j+(h+1) ≤ m) _) (PV.radius_nonneg _)

end GsqgSingular.Horizontal
