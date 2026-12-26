/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetSource
public import GsqgSingular.PacketBudgetCarrier

@[expose] public section

/-!
# Simultaneous smallness in the physical scale

The early part pays the full polynomial cost in Q before using the
exponential gain. The late part only pays the bounded terminal scale.
The integer exponent and both shell masses are fixed before l.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Filter StripTimes

theorem plain_room {c Ω N η : ℝ} (hc : 0 < c) (hΩ : 0 ≤ Ω)
    (hη : 0 < η) (E : ℝ) (m : ℕ) :
    ∀ᶠ l : ℝ in atTop,
      ∀ T U X Y : ℝ, 0 ≤ T → T ≤ 2 * q l ^ ⌈E⌉₊ → 0 ≤ U → U ≤ edge c l →
      0 ≤ X → X ≤ N → Y ≤ N → T^m * U * X + Ω^m * start l * Y ≤ η := by
  let n := ⌈E⌉₊ * m
  filter_upwards [epsilon_small (half_pos hη) (↑(n+1:ℕ)) 0,
    tendsto_q.eventually_ge_atTop (2^m * N),
    edge_bounds hc (by linarith : c < (2*c+2)/2),
    tendsto_next.eventually (power_small (Ω^m * N)
      (by norm_num : (-78:ℝ) < 0) (half_pos hη))] with l hi hq he hj
  rw [Real.rpow_natCast,Real.rpow_zero,mul_one] at hi
  rw [Real.rpow_zero,mul_one] at hj
  intro T U X Y hT hT' hU hU' hX hX' hY'
  have hq₀ := q_pos l
  have hε := epsilon_pos l
  have hs : 0 ≤ start l := he.1.le.trans he.2.1
  have hu := hU'.trans he.2.2.2.2.1
  have h₁ : T^m * U * X ≤ η / 2 := by
    refine le_trans ?_ hi
    calc
      _ ≤ (2 * q l ^ ⌈E⌉₊)^m * epsilon l^3 * N :=
        mul_le_mul (mul_le_mul (pow_le_pow_left₀ hT hT' m) hu hU (by positivity))
          hX' hX (by positivity)
      _ = (2^m*N) * q l^n * epsilon l^3 := by rw [mul_pow,←pow_mul]; unfold n; ring
      _ ≤ q l * q l^n * epsilon l^3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq (by positivity))
          (by positivity)
      _ = _ := by rw [pow_succ' (q l) n]
  have h₂ : Ω^m * start l * Y ≤ η / 2 := by
    refine (mul_le_mul_of_nonneg_left hY' (mul_nonneg (pow_nonneg hΩ _) hs)).trans ?_
    rw [mul_right_comm]
    exact hj
  exact (add_le_add h₁ h₂).trans_eq (add_halves η)

end GsqgSingular.PacketBudget
