/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareGlueResidual

@[expose] public section

/-!
# One transition at the paper's budgets

All losses from fixed-order rotations, the two products, and the
separated part of the younger velocity are counted explicitly.
-/

noncomputable section
open Set Filter Real
open scoped ContDiff Topology
namespace GsqgSingular.BareGlue
open Scales

variable {M α ν E V P q K : ℝ}

theorem transition_cost (_ha : 1 < α) (hM : 4 ≤ M)
    (hcost : EarlyKernel.cost α ≤ exp M) (hν : |ν| ≤ exp M)
    (hV : 0 ≤ V) (hV' : V ≤ exp M) (hE : E ≤ exp M) :
    transitionCost α ν 6 (exp (-50000*M)) (exp (-240*M)) (exp (-240*M))
      (exp (-400*M)) V E ≤ exp (-80*M) := by
  have h₀ : exp (-50000*M) ≤ exp (-240*M) := exp_le_exp.mpr (by linarith)
  have h₁ : EarlyKernel.cost α * |ν| * exp (-400*M) * V ≤ exp (-240*M) := by
    calc
      _ ≤ exp M * exp M * exp (-400*M) * exp M := by gcongr
      _ ≤ exp (-240*M) := by
        rw [← exp_add,← exp_add,← exp_add]
        exact exp_le_exp.mpr (by linarith)
  have h₂ : E * exp (-400*M) ≤ exp (-240*M) := by
    apply (mul_le_mul_of_nonneg_right hE (exp_pos _).le).trans
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith)
  have h₃ : (256:ℝ) ≤ exp (80*M) := by linarith [add_one_le_exp (80*M)]
  have h₄ : (45184:ℝ) * exp (-240*M) ≤ exp (-80*M) := by
    calc
      _ ≤ exp (80*M) * exp (80*M) * exp (-240*M) := by
        apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
        exact (by norm_num : (45184:ℝ) ≤ 256*256).trans
          (mul_le_mul h₃ h₃ (by norm_num) (exp_pos _).le)
      _ = exp (-80*M) := by rw [← exp_add,← exp_add]; congr 1; ring
  rw [transitionCost]
  refine max_le (le_trans ?_ h₄) (exp_le_exp.mpr (by linarith))
  norm_num at h₁ h₂ ⊢
  rw [neg_mul,neg_mul] at h₀
  linarith only [h₀,h₁,h₂]

theorem profile_cost (hq : 2 ≤ q) (hK : 493 ≤ K) (hP : P ≤ q^K) :
    q^(493:ℕ) + P ≤ q^(K+1) := by
  have hq' : 0 < q := by linarith
  have h₁ : q^(493:ℕ) ≤ q^K := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; exact hK)
  rw [Real.rpow_add_one hq'.ne']
  exact (add_le_add h₁ hP).trans (by
    rw [← two_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left hq (Real.rpow_nonneg hq'.le _))

/-- The same real power budget works for any fixed polynomial degree.
No integer rounding of the exponent of the derivative cost is needed. -/
theorem power_room (hq : 1 ≤ q) (hP : 0 ≤ P) (hPq : P ≤ q) (hM : q^2 ≤ M) :
    q^P ≤ exp M := by
  have hq' := zero_lt_one.trans_le hq
  rw [Real.rpow_def_of_pos hq',exp_le_exp]
  have hlog := Real.log_le_sub_one_of_pos hq'
  exact (mul_le_mul (hlog.trans (by linarith)) hPq hP hq'.le).trans
    ((sq q).symm.le.trans hM)

theorem eventual_cost (C : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ m : ℝ, 2 ≤ m → ∀ j : ℕ, C ≤ exp (Q b j ^ m) := by
  filter_upwards [eventually_ge_atTop (40:ℝ),eventually_ge_atTop C] with b hb hc
  intro m hm j
  have hq : b ≤ Q b j := by
    have h₀ := Scales.Q_strictMono (by linarith : 0 < b) |>.monotone
    have he : b ≤ Q b 0 := by
      rw [Q_zero]
      nlinarith [Real.add_one_le_exp (b^2)]
    exact he.trans (h₀ (Nat.zero_le _))
  have h₁ : Q b j ≤ Q b j ^ m := by
    simpa using Real.rpow_le_rpow_of_exponent_le (one_le_Q b j)
      (by linarith : (1:ℝ) ≤ m)
  exact hc.trans (hq.trans (h₁.trans (by linarith [Real.add_one_le_exp (Q b j ^ m)])))

theorem wave_cost {b m : ℝ} (hb : 40 ≤ b) (hm : 2 ≤ m) (j : ℕ)
    (hν : |ν| ≤ 4*H b j) : |ν| ≤ exp (Q b j ^ m) := by
  have hq := GlobalEnergy.large_Q hb j
  have hq' := one_le_Q b j
  have h₀ : (Q b j)^2 ≤ Q b j ^ m := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hq' (by norm_num; exact hm)
  have h₁ : 4 * H b j ≤ Q b j ^ (4:ℝ) := by
    rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast, pow_succ]
    exact (mul_le_mul (by linarith : 4 ≤ Q b j) (H_le_Q_cube b j)
      (H_pos b j).le (Q_pos b j).le).trans_eq (mul_comm _ _)
  exact hν.trans (h₁.trans (power_room hq' (by norm_num) (by linarith) h₀))

end GsqgSingular.BareGlue
