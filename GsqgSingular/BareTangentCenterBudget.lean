/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldBudget
public import GsqgSingular.Stretch

@[expose] public section

/-!
# Room for the central trajectories

The bounds below use only a polynomial loss in the shear and the
zeroth-order exterior estimate. All thresholds are uniform in the row.
-/

noncomputable section
open Real Set Filter
namespace GsqgSingular.BareTangent

open MovingFrame Scales

variable {α q η D S B C b : ℝ}

theorem shear_norm (M : Mat) {e : Point} (he : dot e e = 1) :
    |shear M e| ≤ 4*‖M‖ := by
  have h₁ : ‖M (1,0)‖ ≤ ‖M‖ := by
    simpa [Prod.norm_def] using M.le_opNorm (1,0)
  have h₂ : ‖M (0,1)‖ ≤ ‖M‖ := by
    simpa [Prod.norm_def] using M.le_opNorm (0,1)
  simp only [Prod.norm_def,norm_eq_abs,max_le_iff] at h₁ h₂
  exact Stretch.shear_bound M he h₁.1 h₂.1 h₁.2 h₂.2

theorem central_room (hq : 4 ≤ q) (hD : 1 ≤ D) (hS : 0 ≤ S) (ht : S ≤ q)
    (hB : B ≤ q^4) (hη : η*S ≤ 1/10) :
    16*D + 4*(B+η)*S ≤ D*q^1000/2 := by
  have hq' : 1 ≤ q := by linarith
  have hq'' : 0 < q := by linarith
  have hD' : 0 < D := by linarith
  have hh : 64 ≤ q^3 := (show (64:ℝ) = 4^3 by norm_num).le.trans
    (pow_le_pow_left₀ (by norm_num) hq 3)
  have hp : 64 * (D*q^5) ≤ D*q^1000 := calc
    _ ≤ q^3 * (D*q^5) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = D*q^8 := by ring
    _ ≤ D*q^1000 := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hq' (by decide : 8 ≤ 1000)) hD'.le
  have hd : D ≤ D*q^5 := le_mul_of_one_le_right hD'.le (one_le_pow₀ hq')
  have hbs : B*S ≤ D*q^5 := calc
    _ ≤ q^4*q := mul_le_mul hB ht hS (by positivity)
    _ = q^5 := (pow_succ q 4).symm
    _ ≤ D*q^5 := le_mul_of_one_le_left (by positivity) hD
  linarith only [hp,hd,hD,hbs,hη]

theorem central_decay (ha : 1 < α) (hC : 0 < C) :
    ∀ᶠ b : ℝ in atTop, ∀ i : ℕ,
      let D := exp (α/100 * √(L b i))
      D ^ (-(α-1)/2) * C * Q b (i+1) ≤ 1/10 := by
  have hp : 0 < (α-1)/2*(α/100) := by
    have h := sub_pos.mpr ha
    have := zero_lt_one.trans ha
    positivity
  filter_upwards [uniform_log_cost (p := 1/2) (q := 0) (by norm_num) (by norm_num)
    hp (log 10 + log C) 0 (25/16) 0] with b hb
  intro i D
  have hD : 0 < D := exp_pos _
  have hq := Q_pos b (i+1)
  have hlog : log D = α/100 * L b i ^ (1/2:ℝ) := by
    rw [show D = exp _ from rfl,log_exp,sqrt_eq_rpow]
  rw [← log_le_log_iff (by positivity) (by norm_num),log_mul (by positivity) hq.ne',
    log_mul (by positivity) hC.ne',log_rpow hD,hlog,log_Q,log_L_succ,
    log_div (by norm_num) (by norm_num),log_one]
  linarith only [hb i]

theorem central_shear (hb : 0 < b) (i : ℕ) (hC : 32*C^2 ≤ Q b (i+1))
    (M : Mat) {e : Point} (he : dot e e = 1)
    (hM : ‖M‖ ≤ C^2 * (8*H b i)) :
    |shear M e| ≤ Q b (i+1)^4 := by
  have hh := (H_le_Q_cube b i).trans
    (pow_le_pow_left₀ (Q_pos b i).le ((Q_strictMono hb).monotone (Nat.le_succ i)) 3)
  calc
    _ ≤ 4*‖M‖ := shear_norm M he
    _ ≤ 32*C^2 * H b i := by linarith
    _ ≤ Q b (i+1) * Q b (i+1)^3 :=
      mul_le_mul hC hh (H_pos b i).le (Q_pos _ _).le
    _ = _ := by ring

end GsqgSingular.BareTangent
