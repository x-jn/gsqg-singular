/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.Spec
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A factorial majorant for two differentiated factors

For positive offsets i and j, the factor i! j!/(i+j+1)! absorbs the
product of the two Gevrey weights. It splits exactly into the two
factors with offsets (i+1,j) and (i,j+1), so a directional Leibniz
induction incurs no exponential factor in the number of derivatives.
-/

noncomputable section
namespace GsqgSingular.BareTangent

def weight (A : ℝ) (k : ℕ) := A ^ k * (k.factorial : ℝ) ^ 4

def splitWeight (i j : ℕ) :=
  (i.factorial : ℝ) * (j.factorial : ℝ) / ((i + j + 1).factorial : ℝ)

variable {A : ℝ} {i j k m : ℕ}

theorem fact_pos (k : ℕ) : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k

theorem weight_nonneg (hA : 0 ≤ A) (k : ℕ) : 0 ≤ weight A k :=
  mul_nonneg (pow_nonneg hA _) (by positivity)

theorem weight_pos (hA : 0 < A) (k : ℕ) : 0 < weight A k :=
  mul_pos (pow_pos hA _) (pow_pos (fact_pos _) _)

@[simp] theorem weight_zero (A : ℝ) : weight A 0 = 1 := by simp [weight]

theorem weight_mono (hA : 1 ≤ A) (h : i ≤ j) : weight A i ≤ weight A j :=
  mul_le_mul (pow_le_pow_right₀ hA h)
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.factorial_le h) _)
    (by positivity) (pow_nonneg (zero_le_one.trans hA) _)

theorem splitWeight_pos (i j : ℕ) : 0 < splitWeight i j :=
  div_pos (mul_pos (fact_pos i) (fact_pos j)) (fact_pos _)

theorem splitWeight_step (i j : ℕ) :
    splitWeight (i+1) j + splitWeight i (j+1) = splitWeight i j := by
  unfold splitWeight
  rw [show i+1+j+1 = i+j+1+1 by omega, show i+(j+1)+1 = i+j+1+1 by omega,
    ← add_div, Nat.factorial_succ (i+j+1), Nat.factorial_succ i, Nat.factorial_succ j]
  push_cast
  have h := fact_pos (i+j+1)
  field_simp
  ring

theorem choose_cube (hi : 1 ≤ i) (hj : 1 ≤ j) :
    (i : ℝ) + j + 1 ≤ ((i+j).choose j : ℝ) ^ 3 := by
  have hi' : i+1 ≤ (i+j).choose j := by
    rw [← Nat.choose_symm_add, ← Nat.choose_succ_self_right i]
    exact Nat.choose_le_choose _ (by omega)
  have hj' : j+1 ≤ (i+j).choose j := by
    rw [← Nat.choose_succ_self_right j]
    exact Nat.choose_le_choose _ (by omega)
  have h₁ : (i : ℝ)+1 ≤ (i+j).choose j := by exact_mod_cast hi'
  have h₂ : (j : ℝ)+1 ≤ (i+j).choose j := by exact_mod_cast hj'
  have h₃ : (2 : ℝ) ≤ (i+j).choose j := by exact_mod_cast (show 2 ≤ (i+j).choose j by omega)
  have h₄ : (2 : ℝ) ≤ ((i+j).choose j : ℝ) ^ 2 := by nlinarith
  calc
    _ ≤ ((i+j).choose j : ℝ) * 2 := by linarith
    _ ≤ ((i+j).choose j : ℝ) * ((i+j).choose j : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left h₄ (by positivity)
    _ = _ := by ring

theorem weight_split (hA : 0 ≤ A) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    weight A i * weight A j ≤ weight A (i+j) * splitWeight i j := by
  have hc : ((i+j).factorial : ℝ) =
      ((i+j).choose j : ℝ) * (i.factorial : ℝ) * (j.factorial : ℝ) := by
    exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial i j).symm
  let X := (i.factorial : ℝ) * (j.factorial : ℝ)
  let C := ((i+j).choose j : ℝ)
  have h : X ^ 4 * ((i+j+1).factorial : ℝ) ≤ ((i+j).factorial : ℝ) ^ 4 * X := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one, hc]
    calc
      _ = ((i : ℝ)+j+1) * (C * X^5) := by unfold C X; ring
      _ ≤ C^3 * (C * X^5) := mul_le_mul_of_nonneg_right (choose_cube hi hj)
        (by unfold C X; positivity)
      _ = _ := by unfold C X; ring
  unfold weight splitWeight
  rw [pow_add, ← mul_div_assoc, le_div_iff₀ (fact_pos _)]
  convert mul_le_mul_of_nonneg_left h
    (mul_nonneg (pow_nonneg hA i) (pow_nonneg hA j)) using 1 <;> unfold X <;> ring

theorem two_slots (hA : 0 ≤ A) (hk : k+1 ≤ m) :
    weight A (1+1+k) * splitWeight 1 1 ≤ 3 * A^2 * (m : ℝ)^8 * weight A k := by
  have h₁ : (k : ℝ)+1 ≤ m := by exact_mod_cast hk
  have h₂ : (k : ℝ)+2 ≤ 2 * (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h : ((k : ℝ)+2) * (k+1) ≤ 2 * (m : ℝ)^2 :=
    (mul_le_mul h₂ h₁ (by positivity) (by positivity)).trans_eq (by ring)
  have ht := pow_le_pow_left₀ (by positivity) h 4
  have hβ : splitWeight 1 1 = 1 / 6 := by norm_num [splitWeight, Nat.factorial]
  rw [show 1+1+k = k+2 by omega, weight, weight, pow_add, hβ,
    Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  calc
    _ = (((k : ℝ)+2)*(k+1))^4 * (A^2 * A^k * (k.factorial : ℝ)^4 / 6) := by ring
    _ ≤ (2 * (m : ℝ)^2)^4 * (A^2 * A^k * (k.factorial : ℝ)^4 / 6) :=
      mul_le_mul_of_nonneg_right ht (by positivity)
    _ ≤ _ := by
      have hpos : 0 ≤ A^2 * A^k * (k.factorial : ℝ)^4 * (m : ℝ)^8 := by positivity
      linarith

end GsqgSingular.BareTangent
