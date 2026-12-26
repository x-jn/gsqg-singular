/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.ScalesUniform

@[expose] public section

/-!
# The numerical budget for exterior admissibility

Here b is the logarithm of the first large parameter. The estimates
are simultaneous in all strip indices, with a lower threshold on b
depending on the chosen real exponent.
-/

noncomputable section
open Real Filter
namespace GsqgSingular.OldField
open Scales

variable {α : ℝ}

theorem eventually_budget (ha : 1 < α) (hb : α < 2) :
    ∀ᶠ b : ℝ in atTop, ∀ i : ℕ,
      let D := exp (α/100 * √(L b i))
      let d := D ^ (1-(α-1)/20)
      let R := D * Q b (i+1)^1000
      let τ := exp (-(9/10) * L b i ^ (9/10:ℝ))
      0 < D ∧ 0 < d ∧ d ≤ R ∧ 4*τ*R ≤ 1/4 ∧
        8*H b i*R^2*τ ≤ D^(-(α-1)/2) ∧
        8*H b (i+1)*d^(1-α) ≤ D^(-(α-1)/2) := by
  have hα := zero_lt_one.trans ha
  have hk : 0 < α/100 * ((α-1) * (1/2-(α-1)/20)) :=
    mul_pos (by positivity) (mul_pos (by linarith) (by linarith))
  have h₁ := uniform_log_cost (p := 9/10) (q := 1/2) (ε := 9/10)
    (by norm_num) (by norm_num) (by norm_num) (log 16) 0
    (3 + 2000*(25/16)) ((2+(α-1)/2)*(α/100))
  have h₂ := uniform_log_cost (p := 1/2) (q := 0) (by norm_num) (by norm_num) hk
    (log 8) 0 (3*(25/16)) 0
  filter_upwards [h₁,h₂] with b hx hy
  intro i D d R τ
  have hD : 0 < D := exp_pos _
  have hD' : 1 ≤ D := Real.one_le_exp (mul_nonneg (by positivity) (sqrt_nonneg _))
  have hd : 0 < d := Real.rpow_pos_of_pos hD _
  have hQ := Q_pos b (i+1)
  have hQ' := Q_pos b i
  have hR : 0 < R := mul_pos hD (pow_pos hQ _)
  have ht : 0 < τ := exp_pos _
  have hdR : d ≤ D := by
    exact (Real.rpow_le_rpow_of_exponent_le hD' (show 1-(α-1)/20 ≤ 1 by linarith)).trans_eq
      (Real.rpow_one _)
  have hDR : D ≤ R := le_mul_of_one_le_right hD.le (one_le_pow₀ (one_le_Q b (i+1)))
  have hR' := hD'.trans hDR
  have hlogD : log D = α/100 * L b i ^ (1/2:ℝ) := by
    rw [show D = exp _ from rfl,log_exp,sqrt_eq_rpow]
  have hlogQ : log (Q b (i+1)) = 25/16 * (log (L b i))^2 := by
    rw [log_Q,log_L_succ]
    ring
  have hlogR : log R = α/100 * L b i ^ (1/2:ℝ) + 1000*(25/16)*(log (L b i))^2 := by
    unfold R
    rw [log_mul hD.ne' (pow_pos hQ 1000).ne',log_pow,hlogD,hlogQ]
    push_cast
    ring
  have hlogτ : log τ = -(9/10) * L b i ^ (9/10:ℝ) := log_exp _
  have hmain : 16*H b i*R^2*τ ≤ D^(-(α-1)/2) := by
    calc
      _ ≤ 16*(Q b i)^3*R^2*τ := by gcongr; exact H_le_Q_cube b i
      _ ≤ _ := by
        rw [← log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hD _),
          log_mul (by positivity) ht.ne',log_mul (by positivity) (pow_pos hR _).ne',
          log_mul (by norm_num) (pow_pos hQ' _).ne',log_pow,log_pow,log_rpow hD,
          hlogR,hlogτ,hlogD,log_Q]
        push_cast
        linarith only [hx i]
  have hpow : D^(-(α-1)/2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hD' (by linarith)
  have hH := H_pos b i
  refine ⟨hD,hd,hdR.trans hDR,?_,?_,?_⟩
  · have hm : 16*R*τ ≤ 16*H b i*R^2*τ := by
      rw [show (16:ℝ)*R*τ = 16*1*R*τ by ring]
      gcongr
      · exact one_le_H _ _
      · exact le_self_pow₀ hR' (by decide)
    linarith only [hm,hmain,hpow]
  · exact le_trans (by gcongr; norm_num) hmain
  · calc
      _ ≤ 8*(Q b (i+1))^3*d^(1-α) := by gcongr; exact H_le_Q_cube _ _
      _ ≤ _ := by
        rw [← log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hD _),
          log_mul (by positivity) (Real.rpow_pos_of_pos hd _).ne',
          log_mul (by norm_num) (pow_pos hQ _).ne',log_pow,hlogQ,
          log_rpow hd,log_rpow hD,log_rpow hD (-(α-1)/2),
          hlogD]
        push_cast
        linarith only [hy i]

theorem eventually_Q (K : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ i : ℕ, K ≤ Q b i := by
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop K] with b hb hK
  intro i
  have h := log_L_ge_base (by linarith : 0 < b) i
  exact hK.trans ((show b ≤ (log (L b i))^2 by nlinarith).trans
    (le_trans (by linarith : (log (L b i))^2 ≤ (log (L b i))^2 + 1) (add_one_le_exp _)))

end GsqgSingular.OldField
end
