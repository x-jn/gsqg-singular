/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.ScalesUniform

@[expose] public section

/-!
# Scalar losses for all probe orders

The order bound can be an arbitrary fixed power of Q. The eventual
threshold for the base depends on that power and on α alone.
-/

noncomputable section
open Real Filter
namespace GsqgSingular.OldField
open Scales

variable {α : ℝ}

private theorem pow_control {M : ℕ} {ε q : ℝ}
    (hq : 1 ≤ q) (hM : 1 ≤ (M:ℝ)) (he : 0 ≤ ε)
    (hs : 8*q*(M:ℝ)^2*ε ≤ 1) : (1+ε)^M ≤ 2 := by
  have hq₀ := zero_lt_one.trans_le hq
  have ht : (M:ℝ) ≤ q*(M:ℝ)^2 :=
    (le_self_pow₀ hM (by decide : 2 ≠ 0)).trans (le_mul_of_one_le_left (by positivity) hq)
  have hm := mul_le_mul_of_nonneg_right ht he
  calc
    _ ≤ (exp ε)^M := pow_le_pow_left₀ (by positivity)
      (by rw [add_comm]; exact add_one_le_exp _) _
    _ = exp ((M:ℝ)*ε) := (exp_natCast_mul _ _).symm
    _ ≤ exp (1/2) := exp_le_exp.mpr (by linarith)
    _ ≤ 2 := (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)

private theorem probe_cost {q h ρ : ℝ} {M m : ℕ}
    (hq : 1 ≤ q) (hh : 0 < h) (hr : 0 < ρ) (hM : 1 ≤ (M:ℝ)) (hu : (M:ℝ) ≤ 43*q^m)
    (hs : 128*(43:ℝ)^6*q^(34+6*m)*h^2*ρ ≤ 1) :
    let ε := 16*q^33*(M:ℝ)^4*h^2*ρ
    0 ≤ ε ∧ (1+q^5)*(q^6*(M:ℝ)^2*(h*q^5))^2*ρ ≤ ε ∧
    (1+ε)^M ≤ 2 ∧ ∀ T : ℝ, 0 < T → T ≤ q →
      T*(4*(M:ℝ)^2*ε*(1+ε)^M) ≤ 1 ∧ T*((q^5)^2*(4*h*q^5*(4*(q^6)^2*ρ)))*(h*q^5) ≤ ε := by
  intro ε
  have hq₀ := zero_lt_one.trans_le hq
  have he : 0 ≤ ε := by unfold ε; positivity
  have hcost : 8*q*(M:ℝ)^2*ε ≤ 1 := by
    calc
      _ = 128*q^34*(M:ℝ)^6*h^2*ρ := by unfold ε; ring
      _ ≤ 128*q^34*(43*q^m)^6*h^2*ρ := by gcongr
      _ = 128*(43:ℝ)^6*q^(34+6*m)*h^2*ρ := by
        rw [pow_add q 34 (6*m),Nat.mul_comm 6 m,pow_mul q m 6]
        ring
      _ ≤ _ := hs
  have hexp := pow_control hq hM he hcost
  refine ⟨he,?_,hexp,fun T hT ht => ⟨?_,?_⟩⟩
  · have hu' : 1+q^5 ≤ 2*q^5 := by linarith [one_le_pow₀ hq (n := 5)]
    calc
      _ ≤ 2*q^5*(q^6*(M:ℝ)^2*(h*q^5))^2*ρ := by gcongr
      _ = 2*q^27*(M:ℝ)^4*h^2*ρ := by ring
      _ ≤ _ := by
        unfold ε
        have hp := pow_le_pow_right₀ hq (by decide : 27 ≤ 33)
        gcongr; norm_num
  · calc
      _ ≤ q*(4*(M:ℝ)^2*ε*2) := by gcongr
      _ = 8*q*(M:ℝ)^2*ε := by ring
      _ ≤ _ := hcost
  · calc
      _ ≤ q*((q^5)^2*(4*h*q^5*(4*(q^6)^2*ρ)))*(h*q^5) := by gcongr
      _ = 16*q^33*1*h^2*ρ := by ring
      _ ≤ _ := by
        unfold ε
        have hp : 1 ≤ (M:ℝ)^4 := one_le_pow₀ hM
        gcongr

theorem eventually_probe (ha : 1 < α) (hb : α < 2) (m : ℕ) :
    ∀ᶠ b : ℝ in atTop, ∀ i : ℕ,
      let l := L b i
      let q := Q b (i+1)
      let D := exp (α/100 * √l)
      let d := D^(1-(α-1)/20)
      let R := q^5
      let C := q^6
      let h := exp (l^(1/3:ℝ))
      let ρ := exp (-(α/200)*√l)
      let κ := 4*C^2*ρ
      let n := ⌈q^m⌉₊
      let M := 41+n
      1 ≤ h ∧ h ≤ d ∧ h*R ≤ D*q^1000 ∧ 1 ≤ C*(M:ℝ)^2*(h*R) ∧
      ∃ ε η : ℝ, 0 ≤ ε ∧ (1+R)*(C*(M:ℝ)^2*(h*R))^2*ρ ≤ ε ∧
        0 ≤ η ∧ (1+η)^M ≤ 2 ∧
        ∀ T : ℝ, 0 < T → T ≤ q →
          T*(4*(M:ℝ)^2*ε*(1+ε)^M) ≤ 1 ∧ T*(R^2*(4*h*R*κ))*(h*R) ≤ η := by
  have hα := zero_lt_one.trans ha
  have ha' : 0 < α/200 := by positivity
  let K := 128*(43:ℝ)^6
  have hK : 0 < K := by unfold K; positivity
  let j := 34+6*m
  have h₀ := uniform_log_cost (p := 1/2) (q := 1/3) (by norm_num) (by norm_num) ha'
    (log K) 0 ((j:ℝ)*(25/16)) 2
  have h₁ := uniform_log_cost (p := 1/2) (q := 1/3) (by norm_num) (by norm_num) ha'
    0 0 0 1
  filter_upwards [h₀,h₁] with b hk hh
  intro i l q D d R C h ρ κ n M
  have hl : 0 < l := L_pos _ _
  have hq : 1 ≤ q := one_le_Q _ _
  have hq₀ := zero_lt_one.trans_le hq
  have hD : 0 < D := exp_pos _
  have hD' : 1 ≤ D := one_le_exp (by positivity)
  have hd : d ≤ D := (Real.rpow_le_rpow_of_exponent_le hD'
    (by linarith : 1-(α-1)/20 ≤ 1)).trans_eq (Real.rpow_one _)
  have hh₀ : 1 ≤ h := one_le_exp (by positivity)
  have hh₁ := zero_lt_one.trans_le hh₀
  have hr : 0 < ρ := exp_pos _
  have hdh : h ≤ d := by
    have he : exp (α/200 * √l) = D ^ (1/2:ℝ) := by
      rw [show D = exp _ from rfl,← Real.exp_mul]
      congr 1
      ring
    refine le_trans ?_ (show D ^ (1/2:ℝ) ≤ d from Real.rpow_le_rpow_of_exponent_le hD'
      (by linarith))
    rw [← he,show h = exp _ from rfl,exp_le_exp,sqrt_eq_rpow]
    unfold l
    linarith only [hh i]
  have hM : 1 ≤ (M:ℝ) := by
    unfold M
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hu : (M:ℝ) ≤ 43*q^m := by
    have ht : (n:ℝ) < q^m+1 := Nat.ceil_lt_add_one (by positivity)
    unfold M
    push_cast
    linarith [one_le_pow₀ hq (n := m)]
  have hsmall : K*q^j*h^2*ρ ≤ 1 := by
    have hlogq : log q = 25/16*(log l)^2 := by
      unfold q l
      rw [log_Q,log_L_succ]
      ring
    rw [← log_le_log_iff (by positivity) zero_lt_one,log_one,
      log_mul (by positivity) hr.ne',log_mul (by positivity) (pow_pos hh₁ 2).ne',
      log_mul hK.ne' (pow_pos hq₀ j).ne',log_pow q j,log_pow h 2,hlogq,
      show log h = l^(1/3:ℝ) from log_exp _,show log ρ = -(α/200)*√l from log_exp _,
      sqrt_eq_rpow]
    push_cast
    unfold l
    linarith only [hk i]
  exact ⟨hh₀,hdh,mul_le_mul (hdh.trans hd) (pow_le_pow_right₀ hq (by decide : 5 ≤ 1000))
      (by positivity) hD.le,one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq) (one_le_pow₀ hM))
      (one_le_mul_of_one_le_of_one_le hh₀ (one_le_pow₀ hq)),
    let hcost := probe_cost hq hh₁ hr hM hu hsmall
    ⟨_,_,hcost.1,hcost.2.1,hcost.1,hcost.2.2.1,hcost.2.2.2⟩⟩

end GsqgSingular.OldField
end
