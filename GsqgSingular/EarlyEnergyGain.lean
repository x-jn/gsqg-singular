/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyRate
public import GsqgSingular.PacketBudgetEarly

@[expose] public section

/-!
# Smallness of the lower-order kernel cost

Write h = (Nπ)⁻¹. The product p/h is at most Q⁹. Since α−1 ≤ α/2,
we may increase the exponent of h⁻¹ to α/2 before multiplying by ν.
This proves the gain on the entire first interval with no lower bound
on p other than strict positivity.
-/

noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace GsqgSingular.EarlyEnergy
open StripTimes PacketBudget

variable {Q p h H G F ν α A l : ℝ} {m : ℕ}

theorem kernel_gain (ha : 1 < α) (hb : α < 2) (hQ : 1 ≤ Q) (hp : 0 < p)
    (hh : 0 < h) (ht : h ≤ 1) (_hH : 0 ≤ H) (hF : 0 ≤ F)
    (h₁ : H ≤ Q^(3:ℝ)) (h₂ : F ≤ Q) (h₃ : p ≤ Q^(9:ℝ)*h)
    (hv : ν ≤ H*F*Q^(-1005:ℝ)*p^(α/2)) :
    ν * h^(1-α) ≤ Q^(-990:ℝ) := by
  have hq := zero_lt_one.trans_le hQ
  have hi := inv_pos.mpr hh
  have hh' : 1 ≤ h⁻¹ := one_le_inv₀ hh |>.mpr ht
  have hlow : p*h⁻¹ ≤ Q^(9:ℝ) := by
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ hh).mpr h₃
  have hcost : p^(α/2)*h^(1-α) ≤ Q^(9:ℝ) := by
    rw [show 1-α = -(α-1) by ring, Real.rpow_neg hh.le, ← Real.inv_rpow hh.le]
    have hstep := Real.rpow_le_rpow_of_exponent_le hh' (show α-1 ≤ α/2 by linarith)
    refine (mul_le_mul_of_nonneg_left hstep (Real.rpow_nonneg hp.le _)).trans ?_
    rw [← Real.mul_rpow hp.le hi.le]
    exact (Real.rpow_le_rpow (mul_nonneg hp.le hi.le) hlow (by linarith)).trans
      (Real.rpow_le_self_of_one_le
        (Real.one_le_rpow hQ (by norm_num : (0:ℝ) ≤ 9)) (by linarith))
  have hs := mul_le_mul_of_nonneg_right hv (Real.rpow_nonneg hh.le (1-α))
  rw [mul_assoc] at hs
  refine (hs.trans (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul h₁ h₂ hF (by positivity)) (by positivity : 0 ≤ Q^(-1005:ℝ))) hcost
    (by positivity) (by positivity))).trans ?_
  rw [← Real.rpow_add_one hq.ne', ← Real.rpow_add hq, ← Real.rpow_add hq]
  exact Real.rpow_le_rpow_of_exponent_le hQ (by norm_num)

theorem gain_nu (ha : 1 < α) (hh : 0 < h) (ht : h ≤ 1)
    (hv : 0 ≤ ν) (hg : ν*h^(1-α) ≤ A) : ν ≤ A :=
  (le_mul_of_one_le_right hv
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh ht (sub_nonpos.mpr ha.le))).trans hg

theorem gain_sum {C : ℝ} (ha : 1 < α) (hh : 0 < h) (ht : h ≤ 1)
    (hv : 0 ≤ ν) (hC : 0 ≤ C) (hg : ν*h^(1-α) ≤ A) :
    ν * (C + C*h^(1-α)) ≤ 2*C*A := by
  linarith only [mul_le_mul_of_nonneg_left (gain_nu ha hh ht hv hg) hC,
    mul_le_mul_of_nonneg_left hg hC]

theorem Scale.exponential_caps {P N K J : ℝ} (s : Scale p h P N K)
    (_hG : 0 ≤ G) (hJ : K ≤ exp J) (h₀ : 1 ≤ exp G*p) (hP : P ≤ exp (G+J)) (m : ℕ) :
    Caps m p h (exp (((m:ℝ)+1)*(G+J))) := by
  have hA := s.large.trans hP
  have he : 1 ≤ exp (G+J)*h := by
    rw [exp_add, mul_assoc]
    exact h₀.trans (mul_le_mul_of_nonneg_left
      (s.high.trans (mul_le_mul_of_nonneg_right hJ s.pos.le)) (exp_pos _).le)
  have h := s.caps hA he hP m
  rwa [← Real.exp_natCast_mul, Nat.cast_add, Nat.cast_one] at h

/-- The factor Q⁹ does not fit in the late-clock estimate with Q⁵.
Only a subexponential loss is needed on this interval. -/
theorem clock_caps {G : ℝ} (hG : 0 ≤ G) (m : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ p h : ℝ,
      Scale p h (l^2) ((q l)^5) ((q l)^5*(q l)^4) →
      1 ≤ exp (G*l)*p → Caps m p h (exp ((((m:ℝ)+1)*(G+1))*l)) := by
  filter_upwards [eventually_ge_atTop 0, power_absorbed 1 2 zero_lt_one,
    log_losses 0 9 0 (by norm_num : (0:ℝ)<1)
      (by norm_num : (1:ℝ)/2 < 1) zero_lt_one] with l hl hp hq
  intro p h hs hmin
  rw [one_mul, Real.rpow_two, Real.rpow_one] at hp
  have hQ := q_ge_one l
  have h₀ : (q l)^5*(q l)^4 ≤ exp l := by
    rw [← pow_add]
    have hu : 9 * log (q l) ≤ l := by
      simp only [zero_add, zero_mul, add_zero, one_mul, Real.rpow_one] at hq
      exact hq
    rw [← Real.log_le_log_iff (pow_pos (q_pos l) _) (exp_pos _), Real.log_pow, Real.log_exp]
    norm_num
    exact hu
  have hb : l^2 ≤ exp (G*l+l) := by
    refine hp.trans (le_trans ?_ (le_mul_of_one_le_left (exp_pos _).le
      (Real.one_le_exp (mul_nonneg hG hl)) |>.trans_eq (exp_add _ _).symm))
    exact (le_self_pow₀ hQ (show (5+4:ℕ) ≠ 0 by decide)).trans (by rwa [pow_add])
  rw [show ((m:ℝ)+1)*(G+1)*l = ((m:ℝ)+1)*(G*l+l) by ring]
  exact hs.exponential_caps (mul_nonneg hG hl) h₀ hmin hb m

end GsqgSingular.EarlyEnergy
