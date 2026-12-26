/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphTransform
public import GsqgSingular.PacketBudgetCutoffScale

@[expose] public section

/-!
# Optimized Gevrey decay and both branches of the cutoff estimate

The order is the integer part of sqrt(|k| / (e B)). At very small
frequencies the support bound replaces division by the frequency.
-/

noncomputable section
open Real
namespace GsqgSingular.LateGraph
open PacketBudget (plateau)

theorem optimize_moments {x v A B : ℝ} (hx : 0 ≤ x) (hA : 0 < A) (hB : 0 < B)
    (h : ∀ n : ℕ, x^n * v ≤ A * B^n * (n.factorial:ℝ)^2) :
    v ≤ A * exp 1 * exp (-((√(exp 1*B))⁻¹) * √x) := by
  let y := (√(exp 1*B))⁻¹ * √x
  let n := ⌊y⌋₊
  have hf : (n:ℝ) ≤ y := Nat.floor_le (by unfold y; positivity)
  have hy : y ≤ (n:ℝ)+1 := (Nat.lt_floor_add_one y).le
  have h₁ : v ≤ A * exp (-(n:ℝ)) := by
    rcases eq_or_lt_of_le hx with he|hp
    · have hn : n = 0 := by simp [n,y,← he]
      simpa [hn] using h 0
    have hs := pow_le_pow_left₀ (by positivity) hf 2
    rw [show y = √x / √(exp 1*B) by unfold y; rw [inv_mul_eq_div],
      div_pow, sq_sqrt hx, sq_sqrt (by positivity), le_div_iff₀ (by positivity)] at hs
    have ht : B * (n:ℝ)^2 ≤ x * exp (-1) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
      convert hs using 1
      ring
    have hb : (n.factorial:ℝ) ≤ (n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
    apply (mul_le_mul_iff_right₀ (pow_pos hp n)).mp
    calc
      _ ≤ A * B^n * (n.factorial:ℝ)^2 := h n
      _ ≤ A * B^n * ((n:ℝ)^n)^2 := by gcongr
      _ = A * (B * (n:ℝ)^2)^n := by rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n 2]; ring
      _ ≤ A * (x * exp (-1))^n := by gcongr
      _ = x^n * (A * exp (-(n:ℝ))) := by
        rw [mul_pow, ← Real.exp_natCast_mul, mul_neg_one]
        ring
  apply h₁.trans
  rw [mul_assoc, ← Real.exp_add, neg_mul]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
    change -(n:ℝ) ≤ 1 + -y
    linarith)) hA.le

theorem bump_transform_decay :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ k, ‖transform bump k‖ ≤ A * exp (-c * √|k|) := by
  obtain ⟨A,B,hA,hB,h⟩ := bump_transform_moments
  exact ⟨A * exp 1, (√(exp 1*B))⁻¹, by positivity, by positivity,
    fun k => optimize_moments (abs_nonneg k) hA hB (fun n => h n k)⟩

theorem window_transform_decay :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ M : ℝ, 1 ≤ M → ∀ k,
      ‖transform (window M) k‖ ≤ A * plateau M |k| * exp (-c * √|k|) := by
  obtain ⟨A,c,hA,hc,h⟩ := bump_transform_decay
  let C := max (3 * exp c) (2 * A)
  have hC : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C,c,hC,hc,fun M hM k => ?_⟩
  have hp := zero_lt_one.trans_le hM
  rcases le_total |k| M⁻¹ with hk|hk
  · have he : plateau M |k| = M := by
      by_cases hz : |k| = 0
      · simp [plateau,hz]
      rw [plateau,ite_eq_right hz,min_eq_left]
      exact le_inv_of_le_inv₀ (lt_of_le_of_ne' (abs_nonneg _) hz) hk
    have ht : √|k| ≤ 1 := Real.sqrt_le_one.mpr (hk.trans (inv_le_one_of_one_le₀ hM))
    have hv : 1 ≤ exp c * exp (-c * √|k|) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    rw [he]
    calc
      _ ≤ 3*M := window_transform_zero_bound hM k
      _ ≤ 3*M*(exp c * exp (-c * √|k|)) := le_mul_of_one_le_right (by positivity) hv
      _ = 3*exp c*M * exp (-c * √|k|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le) (by positivity)
  · have hkp := (inv_pos.mpr hp).trans_le hk
    have he : plateau M |k| = |k|⁻¹ := by
      rw [plateau,ite_eq_right hkp.ne',min_eq_right]
      exact inv_le_of_inv_le₀ hp hk
    rw [he]
    apply (mul_le_mul_iff_right₀ hkp).mp
    calc
      _ ≤ 2 * ‖transform bump k‖ := window_transform_order hp.le k
      _ ≤ 2 * (A * exp (-c * √|k|)) := by gcongr; exact h k
      _ = (2*A) * exp (-c * √|k|) := by ring
      _ ≤ C * exp (-c * √|k|) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = |k| * (C * |k|⁻¹ * exp (-c * √|k|)) := by field_simp

end GsqgSingular.LateGraph
