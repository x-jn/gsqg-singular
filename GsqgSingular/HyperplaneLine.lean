module

public import GsqgSingular.HyperplaneGrowth

@[expose] public section

/-!
# Norms of the rank-one frozen projections

The same scalar estimate controls the growing and decaying projection.
Their sum is diagonal in the two graph coordinates. Its bound has no
inverse power of the eigenvalue.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {κ a A : ℝ} {x y : E}

def growing (x y : E) : Pair E := WithLp.toLp 2 (x,y)

theorem growing_bracket (x y : E) (X : Pair E) :
    bracket (pairRotation E) (growing x y) X = ⟪y,X.fst⟫ - ⟪x,X.snd⟫ :=
  pair_bracket _ _

theorem modeTerminal_bracket (x y : E) (X : Pair E) :
    bracket (pairRotation E) (modeTerminal x y) X = -⟪y,X.fst⟫ - ⟪x,X.snd⟫ := by
  change bracket (pairRotation E) (growing x (-y)) X = _
  rw [growing_bracket, inner_neg_left]

theorem lines_pairing (x y : E) :
    bracket (pairRotation E) (modeTerminal x y) (growing x y) = -2 * ⟪x,y⟫ := by
  rw [modeTerminal_bracket]
  change -⟪y,x⟫ - ⟪x,y⟫ = _
  rw [real_inner_comm y x]
  ring

theorem project_growing (x y : E) (X : Pair E) :
    project (pairRotation E) (growing x y) (modeTerminal x y) X =
      ((⟪y,X.fst⟫ + ⟪x,X.snd⟫) / (2 * ⟪x,y⟫)) • growing x y := by
  rw [project_apply, lines_pairing, modeTerminal_bracket, neg_mul, ← neg_add', neg_div_neg_eq]

theorem project_decaying (x y : E) (X : Pair E) :
    project (pairRotation E) (modeTerminal x y) (growing x y) X =
      ((⟪y,X.fst⟫ - ⟪x,X.snd⟫) / (2 * ⟪x,y⟫)) • modeTerminal x y := by
  rw [project_apply, bracket_swap _ (growing x y) (modeTerminal x y), lines_pairing,
    growing_bracket, neg_mul, neg_neg]

omit [InnerProductSpace ℝ E] in
theorem norm_pair_le (X : Pair E) : ‖X‖ ≤ ‖X.fst‖ + ‖X.snd‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  linarith only [mul_nonneg (norm_nonneg X.fst) (norm_nonneg X.snd)]

theorem project_sum_apply (x y : E) (X : Pair E) :
    project (pairRotation E) (modeTerminal x y) (growing x y) X +
      project (pairRotation E) (growing x y) (modeTerminal x y) X =
    growing ((⟪y,X.fst⟫ / ⟪x,y⟫) • x) ((⟪x,X.snd⟫ / ⟪x,y⟫) • y) := by
  rw [project_decaying, project_growing]
  let b := ⟪y,X.fst⟫
  let c := ⟪x,X.snd⟫
  let z := ⟪x,y⟫
  apply (WithLp.equiv 2 (E × E)).injective
  apply Prod.ext
  · change ((b - c) / (2*z)) • x + ((b+c) / (2*z)) • x = (b / z) • x
    rw [← add_smul, ← add_div, show b - c + (b + c) = 2 * b by ring,
      mul_div_mul_left _ _ (two_ne_zero' ℝ)]
  · change ((b - c) / (2*z)) • (-y) + ((b+c) / (2*z)) • y = (c / z) • y
    rw [smul_neg, ← neg_smul, ← add_smul, ← neg_div, ← add_div,
      show -(b - c) + (b + c) = 2 * c by ring, mul_div_mul_left _ _ (two_ne_zero' ℝ)]

/-- The estimates supplied by the frozen spectral construction. -/
structure LineData (κ a A : ℝ) (x y : E) : Prop where
  freq : 0 < κ
  rate : 0 < a
  coeff : 1 ≤ A
  freq_le : κ ≤ A
  rate_le : a ≤ A
  angle : 0 < |⟪x,y⟫|
  norm_x : ‖x‖ ≤ A
  norm_y : ‖y‖ ≤ A * |⟪x,y⟫|
  long : κ * ‖y‖ ≤ A
  threshold : a ≤ A * |⟪x,y⟫|

def projectionCost (A a : ℝ) := A ^ 2 * (1 + A / a)

def speedCost (A : ℝ) := (2 * A + 1) * A ^ 2 * (A + A)

namespace LineData

variable (w : LineData κ a A x y)
include w

theorem neg : LineData κ a A x (-y) := by
  refine ⟨w.freq,w.rate,w.coeff,w.freq_le,w.rate_le,?_,w.norm_x,?_,?_,?_⟩
  · simpa only [inner_neg_right, abs_neg] using w.angle
  · simpa only [norm_neg, inner_neg_right, abs_neg] using w.norm_y
  · simpa only [norm_neg] using w.long
  · simpa only [inner_neg_right, abs_neg] using w.threshold

theorem positive : 0 < A := zero_lt_one.trans_le w.coeff

theorem cost_nonneg : 0 ≤ projectionCost A a := by
  have := w.positive
  have := w.rate
  unfold projectionCost
  positivity

theorem pair_bound : ‖growing x y‖ ≤ A * (1 + κ⁻¹) := by
  have hy : ‖y‖ ≤ A * κ⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ w.freq, mul_comm]
    exact w.long
  rw [mul_add, mul_one]
  exact (norm_pair_le _).trans (add_le_add w.norm_x hy)

theorem pair_ratio : ‖growing x y‖ / |⟪x,y⟫| ≤ A * (1 + A / a) := by
  have ha : 1 ≤ A / a * |⟪x,y⟫| := by
    rw [div_mul_eq_mul_div, one_le_div w.rate]
    exact w.threshold
  rw [div_le_iff₀ w.angle, mul_assoc, add_mul, one_mul, mul_add]
  rw [add_comm (A * |⟪x,y⟫|)]
  exact (norm_pair_le (growing x y)).trans
    (add_le_add (w.norm_x.trans (le_mul_of_one_le_right w.positive.le ha)) w.norm_y)

theorem dual_y (z : E) : |⟪y,z⟫| / |⟪x,y⟫| ≤ A * ‖z‖ := by
  rw [div_le_iff₀ w.angle, mul_right_comm]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right w.norm_y (norm_nonneg _))

theorem dual_x (z : E) : |⟪x,z⟫| ≤ A * ‖z‖ :=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right w.norm_x (norm_nonneg _))

theorem sum (X : Pair E) :
    ‖project (pairRotation E) (modeTerminal x y) (growing x y) X +
      project (pairRotation E) (growing x y) (modeTerminal x y) X‖ ≤ 2 * A ^ 2 * ‖X‖ := by
  rw [project_sum_apply]
  refine (norm_pair_le _).trans ?_
  change ‖(⟪y,X.fst⟫ / ⟪x,y⟫) • x‖ + ‖(⟪x,X.snd⟫ / ⟪x,y⟫) • y‖ ≤ _
  simp only [norm_smul, Real.norm_eq_abs, abs_div]
  have h₁ := (w.dual_y X.fst).trans
    (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le E X) w.positive.le)
  have h₂ := (w.dual_x X.snd).trans
    (mul_le_mul_of_nonneg_left (WithLp.norm_snd_le E X) w.positive.le)
  rw [div_mul_eq_mul_div _ _ ‖y‖, mul_div_assoc]
  have hy : ‖y‖ / |⟪x,y⟫| ≤ A := (div_le_iff₀ w.angle).mpr w.norm_y
  have := w.positive
  refine (add_le_add (mul_le_mul h₁ w.norm_x (norm_nonneg _) (by positivity))
    (mul_le_mul h₂ hy (by positivity) (by positivity))).trans_eq ?_
  ring

theorem plus (X : Pair E) :
    ‖project (pairRotation E) (growing x y) (modeTerminal x y) X‖ ≤
      projectionCost A a * star κ X := by
  have hA := w.positive
  have ha := w.rate
  have hk := w.freq
  have hcost (z : ℝ) (hz : 0 ≤ z) : A ^ 2 * z ≤ projectionCost A a * z :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _)
      (le_add_of_nonneg_right (by positivity : 0 ≤ A / a))) hz
  have h₁ : |⟪y,X.fst⟫| / |⟪x,y⟫| * ‖growing x y‖ ≤
      projectionCost A a * ((1 + κ⁻¹) * ‖X.fst‖) := by
    refine (mul_le_mul (w.dual_y _) w.pair_bound (norm_nonneg _) (by positivity)).trans ?_
    exact le_trans (by ring_nf; exact le_rfl) (hcost ((1 + κ⁻¹) * ‖X.fst‖) (by positivity))
  have h₂ : |⟪x,X.snd⟫| / |⟪x,y⟫| * ‖growing x y‖ ≤ projectionCost A a * ‖X.snd‖ := by
    rw [div_mul_eq_mul_div, mul_div_assoc]
    refine (mul_le_mul (w.dual_x _) w.pair_ratio (by positivity) (by positivity)).trans_eq ?_
    unfold projectionCost
    ring
  rw [project_growing, norm_smul, Real.norm_eq_abs, abs_div, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2), star, mul_add]
  have hb : |⟪x,y⟫| ≤ 2 * |⟪x,y⟫| := le_mul_of_one_le_left (abs_nonneg _) (by norm_num)
  refine le_trans ?_ (add_le_add h₁ h₂)
  rw [← add_mul, ← add_div]
  exact mul_le_mul_of_nonneg_right
    (div_le_div₀ (by positivity) (abs_add_le _ _) w.angle hb) (norm_nonneg _)

theorem minus (X : Pair E) :
    ‖project (pairRotation E) (modeTerminal x y) (growing x y) X‖ ≤
      projectionCost A a * star κ X := by
  have he : modeTerminal x (-y) = growing x y := by simp [modeTerminal,growing]
  have h := w.neg.plus X
  rw [he] at h
  exact h

theorem speed (X : Pair E) :
    κ * a * ‖project (pairRotation E) (growing x y) (modeTerminal x y) X‖ ≤
      speedCost A * ‖X‖ := by
  have hk := w.freq
  have ha := w.rate
  have hA := w.positive
  have h := mul_le_mul_of_nonneg_left
    ((w.plus X).trans (mul_le_mul_of_nonneg_left (star_le w.freq X) w.cost_nonneg))
    (mul_nonneg hk.le ha.le)
  refine h.trans ?_
  have heq : κ * a * (projectionCost A a * ((2 + κ⁻¹) * ‖X‖)) =
      (2 * κ + 1) * A ^ 2 * (a + A) * ‖X‖ := by
    unfold projectionCost
    field_simp
  rw [heq]
  unfold speedCost
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_right (by linarith only [w.freq_le]) (sq_nonneg _))
    (add_le_add w.rate_le le_rfl) (by positivity) (by positivity)) (norm_nonneg _)

end LineData
end GsqgSingular.Hyperplane
