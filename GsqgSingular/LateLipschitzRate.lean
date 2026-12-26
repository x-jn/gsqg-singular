/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateLipschitzPhysical

@[expose] public section

/-!
# Summing the scalar costs

The square of the largest jet is multiplied by the actual iteration
radius. This absorbs all losses involving the exponent A*. The
differentiated term keeps the sharp factor L⁻¹.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateLipschitz
open scoped LateGraph.Moving
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph Propagator

open Filter StripTimes PacketBudget

variable {I : LateGraph.Range} {P : Moving} {α d E l C A e D : ℝ} {m b c : ℕ}

def shearConstant (m : ℕ) (C : ℝ) :=
  1 + ((LateStart.outerCost m + 1) * (2^(m+1)-1)) * (3*C+2)

def squareConstant (I : LateGraph.Range) (m : ℕ) (D : ℝ) :=
  (LateStart.outerCost m * (inverse I ^ m * ((terminal I)^m)^2 * 4) + 1) *
    Series.constant m D 8 (1/16) * 2

def localConstant (I : LateGraph.Range) (m : ℕ) (D C : ℝ) :=
  shearConstant m C + (tangentPrice m D C + squareConstant I m D)

theorem base_nonneg (m : ℕ) (hD : 0 ≤ D) : 0 ≤ Series.constant m D 8 (1/16) := by
  unfold Series.constant Series.majorant
  exact tsum_nonneg fun _ => by positivity

theorem localConstant_pos (I : LateGraph.Range) (m : ℕ) (hD : 0 ≤ D) (hC : 0 ≤ C) :
    0 < localConstant I m D C := by
  have h₁ := LateStart.outerCost_pos m
  have h₂ : 0 ≤ (2:ℝ)^(m+1)-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have h₃ := base_nonneg m hD
  have h₄ := tangentPrice_nonneg m hD hC
  have h₅ := zero_lt_one.trans_le (inverse_one I)
  unfold localConstant shearConstant squareConstant
  positivity

theorem shear_rate (h : linearPrice P m A e ≤ 1/P.L) (C : ℝ) :
    shearPrice P m A e C C (earlyFee P) (1/P.L) ≤ shearConstant m C / P.L := by
  have hd := P.Dpos
  have hl := P.Lpos
  have he : productPrice P m (earlyFee P) (1/P.L) =
      ((LateStart.outerCost m + 1) * (2^(m+1)-1)) / P.L := by
    unfold productPrice earlyFee
    field_simp
  rw [shearPrice,he]
  refine (add_le_add (add_le_add (add_le_add h le_rfl) le_rfl) le_rfl).trans_eq ?_
  unfold shearConstant
  ring

theorem ball_le_one (P : Moving) (α : ℝ) (m : ℕ) :
    P.L ^ (-ballPower α m) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos P.large (neg_nonpos.mpr
    ((by norm_num : (0:ℝ) ≤ 1000).trans (ballPower_ge α m)))

theorem square_rate (I : LateGraph.Range) (P : Moving) (α : ℝ) (m : ℕ) (hD : 0 ≤ D) :
    squarePrice P m D (earlyFee P) (lateFee I α m P.L) (P.L ^ (-ballPower α m)) ≤
      squareConstant I m D / P.L := by
  have hl := P.Lpos
  have hd := P.Dpos
  have h₁ := LateStart.outerCost_pos m
  have h₂ := base_nonneg m hD
  have h₃ := zero_lt_one.trans_le (inverse_one I)
  have h₄ : P.L ^ (2 * loss α m) * P.L ^ (-ballPower α m) ≤ 1/P.L := by
    rw [← Real.rpow_add hl,one_div,← Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_le P.large
    unfold ballPower
    linarith only [loss_nonneg α m]
  have h₅ : P.D * earlyFee P * P.L ^ (-ballPower α m) ≤ 1/P.L := by
    have he : P.D * earlyFee P = 1/P.L := by unfold earlyFee; field_simp
    rw [he]
    exact mul_le_of_le_one_right (by positivity) (ball_le_one P α m)
  let k := LateStart.outerCost m * (inverse I ^ m * ((terminal I)^m)^2 * 4)
  have hk : 0 ≤ k := by unfold k; positivity
  have h₆ := mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left h₄ hk) h₅) (mul_nonneg h₂ (by norm_num : (0:ℝ) ≤ 2))
  exact le_trans (le_of_eq (by unfold squarePrice lateFee k; ring))
    (h₆.trans_eq (by unfold squareConstant k; ring))

theorem gap (h : 4 < P.L) : 1/P.L^40 < 1/4 :=
  one_div_lt_one_div_of_lt (by norm_num) (h.trans_le
    (le_self_pow₀ P.large (by decide : 40 ≠ 0)))

theorem series_room (h : 16 * C ≤ P.L) (hr : P.r₀ = 1/P.L^78) :
    8 * growth P * C ≤ 1/2 := by
  rw [growth,hr]
  have hp : (16 * C) * P.L^5 ≤ P.L^78 :=
    (mul_le_mul_of_nonneg_right h (pow_nonneg P.Lpos.le _)).trans
      ((pow_succ' P.L 5).symm.trans_le (pow_le_pow_right₀ P.large (by decide)))
  calc
    _ = (16 * C * P.L^5 / P.L^78) * (1/2) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by norm_num) ((div_le_one (pow_pos P.Lpos _)).mpr hp)

end GsqgSingular.LateLipschitz
