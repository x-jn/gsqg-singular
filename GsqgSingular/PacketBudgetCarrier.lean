/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudget
public import GsqgSingular.FirstScale

@[expose] public section

/-!
# Truncating the carrier

The argument starts from an absolute bound on the nonlinear series at
the larger radius. A tail starting at degree p+1 is summable at the
smaller radius. The two powers used to normalize its source are removed
explicitly. The degree is fixed before the choice of scales.
-/

noncomputable section
namespace GsqgSingular.PacketBudget

open Real Filter StripTimes

def loss (α : ℝ) (m : ℕ) : ℝ :=
  40 * (FirstScale.lossOrder α : ℝ) * ((m:ℝ) + 1)

def ballPower (α : ℝ) (m : ℕ) : ℝ := 10 * (loss α m + 100)

def degree (B : ℝ) : ℕ := 2 + ⌈(3*B+100)/38⌉₊

def defect (p : ℕ) : ℝ := -38 * ((p-1 : ℕ) : ℝ)

theorem loss_nonneg (α : ℝ) (m : ℕ) : 0 ≤ loss α m := by unfold loss; positivity

theorem ballPower_ge (α : ℝ) (m : ℕ) : 1000 ≤ ballPower α m := by
  unfold ballPower
  linarith [loss_nonneg α m]

theorem ballPower_first (α : ℝ) : ballPower α 5 = FirstScale.periodLoss α := by
  simp [ballPower, loss, FirstScale.periodLoss]

theorem degree_ge (B : ℝ) : 2 ≤ degree B := Nat.le_add_right _ _

theorem defect_le (B : ℝ) : defect (degree B) ≤ -3*B - 138 := by
  have h := Nat.le_ceil ((3*B+100)/38)
  rw [defect, degree, Nat.cast_sub (by omega)]
  push_cast
  linarith

theorem degree_mono : Monotone degree :=
  fun _ _ h => Nat.add_le_add_left (Nat.ceil_mono (by linarith)) _

theorem common_degree (α : ℝ) :
    degree (FirstScale.periodLoss α) ≤ degree (ballPower α 14) := by
  apply degree_mono
  rw [← ballPower_first]
  unfold ballPower loss
  norm_num
  linarith [Nat.cast_nonneg (α := ℝ) (FirstScale.lossOrder α)]

theorem ratio_bound {L r : ℝ} (hL : 1 ≤ L) (hr : r ≤ L ^ (-78:ℝ)) :
    r / L ^ (-40:ℝ) ≤ L ^ (-38:ℝ) ∧ L ^ (-38:ℝ) ≤ 1 := by
  have h := zero_lt_one.trans_le hL
  refine ⟨(div_le_iff₀ (Real.rpow_pos_of_pos h _)).2 ?_,
    Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)⟩
  rw [← Real.rpow_add h, show (-38:ℝ) + (-40) = -78 by norm_num]
  exact hr

/-- A majorant at the larger radius supplies the actual series tail.
The sequence a may already include derivative costs and cutoff powers. -/
theorem absolute_tail {p : ℕ} {a : ℕ → ℝ} {C μ r R : ℝ}
    (hp : 1 ≤ p) (hμ : 0 < μ) (hr : 0 ≤ r)
    (hR : r / μ ≤ R) (hR₁ : R ≤ 1) (hC : 0 ≤ C)
    (ha : ∀ j, 0 ≤ a j)
    (hs : Summable (fun j => μ^j * a j))
    (hb : ∑' j, μ^j * a j ≤ C*μ^2) :
    Summable (fun i => r^(i+(p+1)) * a (i+(p+1))) ∧
    ∑' i, r^(i+(p+1)) * a (i+(p+1)) ≤ C * r^2 * R^(p-1) := by
  let x := r / μ
  have hx : 0 ≤ x := div_nonneg hr hμ.le
  have hx₁ : x ≤ 1 := hR.trans hR₁
  have he (j : ℕ) : r^j * a j = x^j * (μ^j * a j) := by
    rw [← mul_assoc, ← mul_pow, show x*μ = r from div_mul_cancel₀ _ hμ.ne']
  have hd (i : ℕ) : r^(i+(p+1)) * a (i+(p+1)) ≤
      x^(p+1) * (μ^(i+(p+1)) * a (i+(p+1))) := by
    rw [he]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hx hx₁ (Nat.le_add_left _ _))
      (mul_nonneg (pow_nonneg hμ.le _) (ha _))
  have ht := (summable_nat_add_iff (p+1)).mpr hs
  have htr := ht.mul_left (x^(p+1))
  have hsum := Summable.of_nonneg_of_le (fun i =>
    mul_nonneg (pow_nonneg hr (i+(p+1))) (ha _)) hd htr
  refine ⟨hsum, (hsum.tsum_le_tsum hd htr).trans ?_⟩
  rw [tsum_mul_left]
  have hsub : ∑' i, μ^(i+(p+1)) * a (i+(p+1)) ≤ C*μ^2 := by
    rw [← hs.sum_add_tsum_nat_add (p+1)] at hb
    exact (le_add_of_nonneg_left (Finset.sum_nonneg (s := Finset.range (p+1))
      fun i _ => mul_nonneg (pow_nonneg hμ.le i) (ha i))).trans hb
  refine (mul_le_mul_of_nonneg_left hsub (pow_nonneg hx (p+1))).trans ?_
  calc
    x^(p+1) * (C*μ^2) = C * (x * μ)^2 * x^(p-1) := by
      rw [show p+1 = (p-1)+2 by omega, pow_add]
      ring
    _ ≤ _ := by
      rw [show x*μ = r from div_mul_cancel₀ _ hμ.ne']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hR _) (by positivity)

theorem carrier_tail {p : ℕ} {a : ℕ → ℝ} {C L r : ℝ}
    (hp : 1 ≤ p) (hL : 1 ≤ L) (hr : 0 ≤ r) (hr₀ : r ≤ L ^ (-78:ℝ))
    (hC : 0 ≤ C) (ha : ∀ j, 0 ≤ a j)
    (hs : Summable (fun j => (L^(-40:ℝ))^j * a j))
    (hb : ∑' j, (L^(-40:ℝ))^j * a j ≤ C * (L^(-40:ℝ))^2) :
    Summable (fun i => r^(i+(p+1)) * a (i+(p+1))) ∧
    ∑' i, r^(i+(p+1)) * a (i+(p+1)) ≤ C * r^2 * L ^ defect p := by
  have h := zero_lt_one.trans_le hL
  obtain ⟨h₁, h₂⟩ := ratio_bound hL hr₀
  rw [defect, Real.rpow_mul_natCast h.le]
  exact absolute_tail hp (Real.rpow_pos_of_pos h _) hr h₁ h₂ hC ha hs hb

/-- Normalization on the late interval. -/
theorem late_tail {E C L r r₀ : ℝ} {p : ℕ} (hL : 0 < L)
    (hC : 0 ≤ C) (hr : 0 < r) (hr₀ : r ≤ r₀) (he : E ≤ C*r^2*L^defect p) :
    E / (r₀*r) ≤ C * L^defect p := by
  rw [div_le_iff₀ (mul_pos (hr.trans_le hr₀) hr)]
  refine he.trans ?_
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr₀ hr.le)
    (mul_nonneg hC (Real.rpow_pos_of_pos hL (defect p)).le)
  linarith only [h]

/-- The missing quadratic fundamental makes the next carrier terms
small even after the two inverse factors. -/
theorem carrier_quadratic {L r : ℝ} (hL : 1 ≤ L) (hr : 0 ≤ r)
    (hr₀ : r ≤ L^(-78:ℝ)) :
    r^2 + L^(80:ℝ) * r^3 ≤ 2*L^(2:ℝ)*r^2 ∧ L^(2:ℝ)*r^2 ≤ L^(-76:ℝ)*r := by
  have hl := zero_lt_one.trans_le hL
  have h₁ : L^(80:ℝ)*r ≤ L^(2:ℝ) := by
    refine (mul_le_mul_of_nonneg_left hr₀ (Real.rpow_pos_of_pos hl (80:ℝ)).le).trans ?_
    rw [← Real.rpow_add hl]
    norm_num
  have h₂ : L^(2:ℝ)*r ≤ L^(-76:ℝ) := by
    refine (mul_le_mul_of_nonneg_left hr₀ (Real.rpow_pos_of_pos hl (2:ℝ)).le).trans ?_
    rw [← Real.rpow_add hl]
    norm_num
  constructor
  · have h := Real.one_le_rpow hL (by norm_num : (0:ℝ) ≤ 2)
    linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg r),
      mul_le_mul_of_nonneg_right h (sq_nonneg r)]
  · linarith only [mul_le_mul_of_nonneg_right h₂ hr]

theorem power_small {a b η : ℝ} (C : ℝ) (hab : a < b) (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, C * L^a ≤ η * L^b := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_rpow_atTop (sub_pos.mpr hab)).eventually_ge_atTop (C/η)] with L hL h
  have ht := mul_le_mul_of_nonneg_right ((div_le_iff₀' hη).mp h)
    (Real.rpow_pos_of_pos hL a).le
  rwa [mul_assoc, ← Real.rpow_add hL, sub_add_cancel] at ht

theorem power_exp_small {c η : ℝ} (C a b : ℝ) (hc : 0 < c) (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, C * (L^a * exp (-c*L)) ≤ η * L^b := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a-b) c hc).const_mul C
  rw [mul_zero] at h
  filter_upwards [eventually_gt_atTop 0, h.eventually (gt_mem_nhds hη)] with L hL h'
  have hx := mul_le_mul_of_nonneg_right (le_of_lt h') (Real.rpow_pos_of_pos hL b).le
  rw [mul_assoc, mul_right_comm (L^(a-b)) _ (L^b), ← Real.rpow_add hL, sub_add_cancel] at hx
  exact hx

/-- The initial size requirement for the exact contraction on the first
torus. All three errors can be made smaller than any fixed fraction of
the ball at one threshold. -/
theorem first_source {B c η : ℝ} {p : ℕ} (C : ℝ) (hB : 1000 ≤ B)
    (hp : degree B ≤ p) (hc : 0 < c) (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, C * (L^(78-3*B-500) +
      L^(156:ℝ)*exp (-(c/2)*L) + L^defect p) ≤ η * L^(-B) := by
  have hd : defect p ≤ defect (degree B) := by
    unfold defect
    exact mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (Nat.sub_le_sub_right hp 1)) (by norm_num)
  have h := show 0 < η/3 by positivity
  filter_upwards [power_small C (show 78-3*B-500 < -B by linarith) h,
    power_exp_small C 156 (-B) (by positivity : 0 < c/2) h,
    power_small C (show defect p < -B by linarith [defect_le B]) h]
    with L h₁ h₂ h₃
  linarith only [h₁,h₂,h₃]

/-- Keep the gain of one full power of L between the carrier error and
the target L⁻⁷⁵ r, and between the energy loss and L⁻⁷⁰. -/
theorem derivative_slack {A B : ℝ} (C : ℝ) (hA : 0 ≤ A) (hB : B = 10*(A+100)) :
    ∀ᶠ L : ℝ in atTop,
      C*(L^(A-B) + L^(-76:ℝ)) ≤ L^(-75:ℝ) ∧
      C*(L^(2*A-B) + L^(-71:ℝ)) ≤ L^(-70:ℝ) ∧
      C*L^(5-B) ≤ 1 := by
  have h : (0:ℝ) < 1/2 := by norm_num
  filter_upwards [power_small C (show A-B < -75 by linarith) h,
    power_small C (show (-76:ℝ) < -75 by norm_num) h,
    power_small C (show 2*A-B < -70 by linarith) h,
    power_small C (show (-71:ℝ) < -70 by norm_num) h,
    power_small C (show 5-B < 0 by linarith) zero_lt_one]
    with L h₁ h₂ h₃ h₄ h₅
  rw [Real.rpow_zero, one_mul] at h₅
  exact ⟨by linarith only [h₁,h₂], by linarith only [h₃,h₄], h₅⟩

/-- The moving source, including the finite carrier remainder. -/
theorem moving_source {B : ℝ} {p : ℕ} (C : ℝ) (hB : 1000 ≤ B) (hp : degree B ≤ p) :
    ∀ᶠ l : ℝ in atTop,
      q l ^ (-1/6:ℝ) + C * nextScale l ^ defect p ≤ nextScale l ^ (-2*B) := by
  have hd : defect p ≤ defect (degree B) := by
    unfold defect
    exact mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (Nat.sub_le_sub_right hp 1)) (by norm_num)
  have h := power_small C (show defect p < -2*B by linarith [defect_le B])
    (by norm_num : (0:ℝ) < 1/2)
  have hL : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 5/4)
  filter_upwards [eventually_gt_atTop 0, hL.eventually h,
    power_absorbed 2 (5/4*(2*B)) (by norm_num : (0:ℝ) < 1/6)]
    with l hl h₁ h₂
  have hp' : 0 < nextScale l := Real.rpow_pos_of_pos hl _
  rw [Real.rpow_mul hl.le] at h₂
  change 2 * nextScale l ^ (2*B) ≤ q l ^ (1/6:ℝ) at h₂
  have h₃ := one_div_le_one_div_of_le (by positivity : 0 < 2 * nextScale l ^ (2*B)) h₂
  rw [show (-1/6:ℝ) = -(1/6:ℝ) by ring, Real.rpow_neg (q_pos l).le]
  rw [show -2*B = -(2*B) by ring, Real.rpow_neg hp'.le] at h₁ ⊢
  rw [one_div (q l ^ (1/6:ℝ)), one_div (2 * nextScale l ^ (2*B)),
    mul_inv_rev, ← one_div (2:ℝ)] at h₃
  linarith only [h₁,h₃]

end GsqgSingular.PacketBudget
