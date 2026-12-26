/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszRootTaylor

@[expose] public section

/-!
# Replacing the unknown period in the first correction by the neutral one

Write L=2π n/k and expand its leading power about k=b. The product
of this displacement with the image error is controlled by a quartic
growth term plus a fourth-order image remainder.
-/

noncomputable section
open Set Filter MeasureTheory Real
namespace GsqgSingular.Riesz

variable {α R a b k μ c C : ℝ} {n : ℕ}

def scaleWeight (s k : ℝ) := k^s * (2*π)^(-s)

theorem scaleWeight_pos (hk : 0 < k) (s : ℝ) : 0 < scaleWeight s k := by
  unfold scaleWeight
  positivity

theorem moving_power (hk : 0 < k) (s : ℝ) (n : ℕ) :
    (movingLength n k)^(-s) = scaleWeight s k*(n:ℝ)^(-s) := by
  rw [movingLength,div_rpow (by positivity) hk.le,mul_rpow two_pi_pos.le (Nat.cast_nonneg n),
    div_eq_mul_inv,← Real.rpow_neg hk.le,neg_neg,scaleWeight]
  ring

theorem moving_power_le (hk : 0 < k) (hR : k ≤ R) {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    (movingLength n k)^(-s) ≤ scaleWeight s R*(n:ℝ)^(-s) := by
  rw [moving_power hk]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (rpow_le_rpow hk.le hR hs) (by positivity)) (by positivity)

def slopeWeight (s R : ℝ) := s*R^(s-1)*(2*π)^(-s)

theorem slopeWeight_pos (hR : 0 < R) {s : ℝ} (hs : 0 < s) : 0 < slopeWeight s R := by
  unfold slopeWeight
  positivity

theorem weight_change (ha : 0 < a) (hk : k ∈ Icc a R) (hb : b ∈ Icc a R)
    {s : ℝ} (hs : 1 ≤ s) : |scaleWeight s k - scaleWeight s b| ≤ slopeWeight s R * |k-b| := by
  have h₁ := zero_lt_one.trans_le hs
  have h (t : ℝ) (ht : t ∈ Icc a R) :=
    (hasDerivAt_rpow_const (p:=s) (Or.inl (ha.trans_le ht.1).ne')).mul_const ((2*π)^(-s))
  have hm (t : ℝ) (ht : t ∈ Icc a R) :
      ‖s*t^(s-1)*(2*π)^(-s)‖ ≤ slopeWeight s R := by
    have hp := ha.trans_le ht.1
    rw [Real.norm_of_nonneg (by positivity),slopeWeight]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (rpow_le_rpow hp.le ht.2 (sub_nonneg.mpr hs)) h₁.le)
      (by positivity)
  rw [← Real.norm_eq_abs,← Real.norm_eq_abs (k-b)]
  exact (convex_Icc a R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (h t ht).hasDerivWithinAt) hm hb hk

theorem weight_product (ha : 1 < α) (hn : 0 < n) (hC : 0 < C) (hc : 0 < c)
    (μ : ℝ) (hk : |k-(b-μ^2/c)| ≤ C*(μ^4+(n:ℝ)^(-(α+1)))) :
    |k-b| * (n:ℝ)^(-(α+1)) ≤ (2*C+1/c)*(μ^4+(n:ℝ)^(-(α+3))) := by
  let x := (n:ℝ)^(-(α+1))
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 ≤ x := by unfold x; positivity
  have hu : x ≤ 1 := rpow_le_one_of_one_le_of_nonpos hn' (by linarith)
  have hw : |k-b| ≤ C*(μ^4+x)+μ^2/c := by
    refine (abs_sub_le _ (b-μ^2/c) _).trans (add_le_add hk ?_)
    rw [sub_right_comm b,sub_self,zero_sub,abs_neg,abs_of_nonneg (by positivity)]
  have hs : x^2 ≤ (n:ℝ)^(-(α+3)) := squared_small ha hn'
  have h₁ : μ^2*x ≤ μ^4 + (n:ℝ)^(-(α+3)) := by
    linarith only [hs,sq_nonneg (μ^2-x),sq_nonneg (μ^2+x)]
  have h₂ : (μ^4+x)*x ≤ 2*(μ^4+(n:ℝ)^(-(α+3))) := by
    linarith only [hs,mul_le_mul_of_nonneg_left hu (show 0 ≤ μ^4 by positivity),
      show 0 ≤ μ^4 by positivity,show 0 ≤ (n:ℝ)^(-(α+3)) by positivity]
  refine (mul_le_mul_of_nonneg_right hw hp).trans ?_
  rw [div_eq_mul_inv,one_div]
  linarith only [mul_le_mul_of_nonneg_left h₁ (inv_pos.mpr hc).le,
    mul_le_mul_of_nonneg_left h₂ hC.le]

theorem length_change (ha : 1 < α) (ha' : 0 < a) (hk : k ∈ Icc a R) (hb : b ∈ Icc a R)
    (hn : 0 < n) (hC : 0 < C) (hc : 0 < c)
    (hm : |k-(b-μ^2/c)| ≤ C*(μ^4+(n:ℝ)^(-(α+1)))) :
    |(movingLength n k)^(-(α+1)) - scaleWeight (α+1) b*(n:ℝ)^(-(α+1))| ≤
      slopeWeight (α+1) R*(2*C+1/c)*(μ^4+(n:ℝ)^(-(α+3))) := by
  have hk' := ha'.trans_le hk.1
  have hR := hk'.trans_le hk.2
  rw [moving_power hk',← sub_mul,abs_mul,abs_of_nonneg (by positivity :
    0 ≤ (n:ℝ)^(-(α+1)))]
  refine (mul_le_mul_of_nonneg_right (weight_change ha' hk hb (by linarith : 1 ≤ α+1))
    (by positivity)).trans ?_
  rw [mul_assoc (slopeWeight _ _),mul_assoc (slopeWeight _ _)]
  exact mul_le_mul_of_nonneg_left (weight_product ha hn hC hc μ hm)
    (slopeWeight_pos hR (by linarith)).le

end GsqgSingular.Riesz
