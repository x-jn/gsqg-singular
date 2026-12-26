/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetCarrier

@[expose] public section

/-!
# The scalar reserve for the nonlinear step

All three external errors are required to be no larger than the
square of the ball radius. The largest vertical loss is paid twice
in the quadratic remainder.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
namespace GsqgSingular.FirstGraph.Scale

open PacketBudget

variable {L A B Y b : ℝ}

theorem reserve (hL : 128 ≤ L) (hA : 0 ≤ A) (hB : B = 10*(A+100)) :
    L^159 * (L^(A+1))^2 * L^(-B) ≤ 1/128 := by
  have h₁ : 1 ≤ L := by linarith
  have h₀ := zero_lt_one.trans_le h₁
  calc
    _ = L^((159:ℝ) + ((A+1)+(A+1)) + -B) := by
      conv_rhs => rw [Real.rpow_add h₀,Real.rpow_add h₀,Real.rpow_add h₀,
        show (159:ℝ) = ↑(159:ℕ) by norm_num,Real.rpow_natCast]
      rw [sq]
    _ ≤ L^(-1:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h₁ (by linarith only [hA,hB])
    _ = 1/L := by rw [Real.rpow_neg h₀.le,Real.rpow_one,one_div]
    _ ≤ _ := one_div_le_one_div_of_le (by norm_num) hL

theorem reserve_controls (hL : 1 ≤ L) (hY : 1 ≤ Y) (hb : 0 ≤ b)
    (hs : L^159 * Y^2 * b ≤ 1/128) :
    b ≤ 1 ∧ 2 * (Y*b) ≤ 1/64 ∧ L^158 * b ≤ 1/128 := by
  have hy : Y ≤ Y^2 := by nlinarith only [hY]
  have hy' : Y*b ≤ 1/128 :=
    (mul_le_mul_of_nonneg_right (hy.trans
      (le_mul_of_one_le_left (sq_nonneg Y) (one_le_pow₀ hL))) hb).trans hs
  have hl := zero_lt_one.trans_le hL
  exact ⟨(le_mul_of_one_le_left hb hY).trans (hy'.trans (by norm_num)),
    by linarith only [hy'], (mul_le_mul_of_nonneg_right
      ((pow_le_pow_right₀ hL (by decide : 158 ≤ 159)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hY))) hb).trans hs⟩

variable (hL : 1 ≤ L) (hY : 1 ≤ Y) (hb : 0 ≤ b)
    (hs : L^159 * Y^2 * b ≤ 1/128)

include hL hY hb hs

theorem reserve_ball {u y : ℝ} (hu : u ≤ 1/64) (hy : y ≤ Y) :
    u + 2 * (y*b) ≤ 1/32 := by
  have hh := (reserve_controls hL hY hb hs).2.1
  linarith only [hu,hh,mul_le_mul_of_nonneg_right hy hb]

theorem reserve_error {κ S u g p e : ℝ} (hκ : κ ≤ L) (hS : S ≤ L^157)
    (hκ₀ : 0 ≤ κ) (hS₀ : 0 ≤ S) (hu : u ≤ 1) (hu₀ : 0 ≤ u)
    (hg : g ≤ b^2) (hp : p ≤ b^2) (he : e ≤ b^2) :
    κ * (S * (g + (p*u + e))) ≤ b/4 := by
  have hl := zero_lt_one.trans_le hL
  have hp' := (mul_le_mul_of_nonneg_right hp hu₀).trans (mul_le_of_le_one_right (sq_nonneg b) hu)
  have hh := (reserve_controls hL hY hb hs).2.2
  calc
    _ ≤ κ * (S * (b^2 + (b^2 + b^2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add hg (add_le_add hp' he)) hS₀) hκ₀
    _ ≤ L * (L^157 * (b^2 + (b^2 + b^2))) := by gcongr
    _ = 3 * (L^158 * b) * b := by ring
    _ ≤ 3 * (1/128) * b := by gcongr
    _ ≤ _ := by linarith only [hb]

theorem reserve_step {κ S y g p e d : ℝ} (hκ : κ ≤ L) (hS : S ≤ L^157)
    (hκ₀ : 0 ≤ κ) (hS₀ : 0 ≤ S) (hy : y ≤ Y) (hy₀ : 0 ≤ y)
    (hg : g ≤ b^2) (hp : p ≤ b^2) (he : e ≤ L) (hd : κ * d ≤ 1/8) :
    κ * (d + S * ((e * (2 * (y*b)) + p + g) * y)) ≤ 1/4 := by
  have hl := zero_lt_one.trans_le hL
  have hy' := zero_lt_one.trans_le hY
  have hb' := (reserve_controls hL hY hb hs).1
  have h₁ : b^2 ≤ L * (Y*b) :=
    (by nlinarith only [hb,hb'] : b^2 ≤ b).trans
      ((le_mul_of_one_le_left hb hY).trans (le_mul_of_one_le_left (by positivity) hL))
  have h₂ : e * (2 * (y*b)) ≤ L * (2 * (Y*b)) := by gcongr
  have h₃ : e * (2 * (y*b)) + p + g ≤ 4 * L * (Y*b) := by
    linarith only [h₁,h₂,hp,hg]
  rw [mul_add]
  calc
    _ ≤ 1/8 + L * (L^157 * (4 * L * (Y*b) * Y)) := by
      refine add_le_add hd ?_
      have hp' := mul_le_mul h₃ hy hy₀ (by positivity)
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp' hS₀) hκ₀).trans ?_
      exact mul_le_mul hκ (mul_le_mul_of_nonneg_right hS (by positivity))
        (by positivity) hl.le
    _ = 1/8 + 4 * (L^159 * Y^2 * b) := by ring
    _ ≤ _ := by linarith only [hs]

end GsqgSingular.FirstGraph.Scale
