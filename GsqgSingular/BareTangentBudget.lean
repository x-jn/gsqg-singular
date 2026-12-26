/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentPhysical
public import GsqgSingular.OldFieldBudget

@[expose] public section

/-!
# The scalar budget for a finite bare expansion

Only the threshold on the first scale depends on the fixed polynomial
degree m of the truncation. The exponent controlling all derivatives
through order 41 is independent of m.
-/

noncomputable section
open Real Filter
namespace GsqgSingular.BareTangent
open Scales

variable {q h J P α : ℝ} {m n : ℕ}

def unitCost (α q h : ℝ) (n : ℕ) := q^4 * price α h (q^5) (q^6) (41+n)

def growthCost (α q h : ℝ) (n : ℕ) := 2*q*unitCost α q h n

theorem six_slots (hq : 2 ≤ q) : 1+q^5 ≤ q^6 := by
  have hv := one_le_pow₀ (n := 5) (by linarith : 1 ≤ q)
  rw [show q^6 = q^5*q from pow_succ _ 5]
  nlinarith only [hv,mul_le_mul_of_nonneg_left hq (zero_le_one.trans hv)]

theorem truncation_size (hq : 43 ≤ q) (m : ℕ) : ((41+⌈q^m⌉₊:ℕ):ℝ) ≤ q^(m+1) := by
  have hp : 1 ≤ q^m := one_le_pow₀ (by linarith)
  have hn : (⌈q^m⌉₊:ℝ) < q^m+1 := Nat.ceil_lt_add_one (zero_le_one.trans hp)
  rw [Nat.cast_add,pow_succ]
  push_cast
  linarith only [hp,hn,mul_le_mul_of_nonneg_left hq (zero_le_one.trans hp)]

theorem low_conversion (hq : 2 ≤ q) (hc : ((41:ℕ).factorial:ℝ)^4 * 4 ≤ q)
    {k : ℕ} (hk : k ≤ 41) :
    conversion (q^5) (q^6) k * 4 ≤ q^493 := by
  have h₀ : 1 ≤ q := by linarith
  have h₁ := one_le_pow₀ (n := 6) h₀
  have h₂ : (1+q^5)^k ≤ (q^6)^41 :=
    (pow_le_pow_left₀ (by positivity) (six_slots hq) k).trans (pow_le_pow_right₀ h₁ hk)
  have h₃ : (k.factorial:ℝ)^4*4 ≤ q := by
    have hl : (k.factorial:ℝ) ≤ ((41:ℕ).factorial:ℝ) := by exact_mod_cast Nat.factorial_le hk
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hl 4)
      (by norm_num : (0:ℝ) ≤ 4)).trans hc
  rw [conversion,weight,mul_assoc, mul_assoc ((q^6)^k)]
  exact (mul_le_mul h₂ (mul_le_mul (pow_le_pow_right₀ h₁ hk) h₃ (by positivity)
    (by positivity)) (by positivity) (by positivity)).trans_eq (by ring)

theorem unitCost_nonneg (hb : α < 2) (hq : 0 ≤ q) (hh : 0 < h) (n : ℕ) :
    0 ≤ unitCost α q h n :=
  mul_nonneg (by positivity) (price_nonneg hb hh (by positivity) _ _)

theorem growth_upper (hb : α < 2) (hq : 96 ≤ q) (hh : 0 < h)
    (hc : potentialConstant α ≤ q) (m : ℕ) :
    8 * growthCost α q h ⌈q^m⌉₊ ≤ q^(25+8*(m+1)) * h^(1-α) := by
  have hq' : 0 < q := by linarith
  have hc' := potentialConstant_pos hb
  have hm := truncation_size (by linarith : 43 ≤ q) m
  have h₁ := six_slots (by linarith : 2 ≤ q)
  unfold growthCost unitCost price cost
  calc
    _ ≤ 8 * (2*q*(q^4*(6*q^6*q*h^(1-α)*(q^6)^2*(q^(m+1))^8))) := by gcongr
    _ = 96 * q^(24+8*(m+1)) * h^(1-α) := by
      rw [pow_add q 24, Nat.mul_comm 8, pow_mul]
      ring
    _ ≤ q * q^(24+8*(m+1)) * h^(1-α) := by gcongr
    _ = _ := by rw [← pow_succ',show 24+8*(m+1)+1=25+8*(m+1) by omega]

theorem eventually_growth (ha : 1 < α) (hb : α < 2) (m : ℕ) :
    ∀ᶠ b : ℝ in atTop, ∀ i : ℕ,
      let q := Q b (i+1)
      let h := exp (L b i ^ (1/3:ℝ))
      8 * growthCost α q h ⌈q^m⌉₊ ≤ exp (-51000) := by
  let j := 25+8*(m+1)
  have h₁ := uniform_log_cost (p := 1/3) (q := 0) (ε := α-1)
    (by norm_num) (by norm_num) (by linarith) 51000 0 ((j:ℝ)*(25/16)) 0
  filter_upwards [h₁,OldField.eventually_Q 96,OldField.eventually_Q (potentialConstant α)]
    with b hlog hq hc
  intro i q h
  have hq' : 0 < q := Q_pos _ _
  have hh : 0 < h := exp_pos _
  have hlogq : log q = 25/16 * log (L b i)^2 := by
    rw [show q = Q b (i+1) from rfl,log_Q,log_L_succ]
    ring
  refine (growth_upper hb (hq (i+1)) hh (hc (i+1)) m).trans ?_
  change q^j * h^(1-α) ≤ exp (-51000)
  rw [← log_le_log_iff (by positivity) (exp_pos _),
    log_mul (pow_pos hq' _).ne' (rpow_pos_of_pos hh _).ne',log_pow,hlogq,
    log_rpow hh,show h = exp _ from rfl,log_exp,log_exp]
  linarith only [hlog i]

theorem growth_half : exp (-51000) ≤ 1/2 := by
  rw [exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 51000])

theorem residual_upper (hq : 2 ≤ q)
    (hc : ((41:ℕ).factorial:ℝ)^4 * 4 ≤ q)
    (hJ : 0 ≤ J) (hP : P = 2*q*J) (hs : 8*P ≤ exp (-51000))
    (hm : 1 ≤ m) (hn : n = ⌈q^m⌉₊) :
    conversion (q^5) (q^6) 40 * (4 * J * ((n:ℝ)+1)^2 * (8*P)^n) ≤
      exp (-50000*q^m) := by
  have hq' : 0 < q := by linarith
  have hP' : 0 ≤ P := hP ▸ by positivity
  have hJ' : J ≤ 1 := by
    have h₁ : 1 ≤ 2*q := by linarith
    have h₂ : J ≤ P := (le_mul_of_one_le_left hJ h₁).trans_eq hP.symm
    linarith only [h₂,hs.trans growth_half]
  have hn' : q^m ≤ (n:ℝ) := hn ▸ Nat.le_ceil _
  have hqn : q ≤ (n:ℝ) :=
    (le_self_pow₀ (by linarith : 1 ≤ q) (by omega : m ≠ 0)).trans hn'
  have hqexp : q ≤ exp n := (hqn.trans (le_add_of_nonneg_right zero_le_one)).trans
    (add_one_le_exp _)
  have hconv := low_conversion hq hc (by decide : 40 ≤ 41)
  have hconv' := hconv.trans (pow_le_pow_left₀ hq'.le hqexp _)
  have hp := pow_le_pow_left₀ (by positivity) hs n
  have hr := pow_le_pow_left₀ (by positivity) (add_one_le_exp (n:ℝ)) 2
  calc
    _ = conversion (q^5) (q^6) 40 * 4 * J * ((n:ℝ)+1)^2 * (8*P)^n := by ring
    _ ≤ (exp (n:ℝ))^493 * 1 * (exp (n:ℝ))^2 * (exp (-51000))^n :=
      mul_le_mul (mul_le_mul (mul_le_mul hconv' hJ' hJ (by positivity)) hr
        (by positivity) (by positivity)) hp (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← exp_natCast_mul,← exp_natCast_mul,← exp_natCast_mul,mul_one,← exp_add,← exp_add,exp_le_exp]
      push_cast
      linarith only [hn', Nat.cast_nonneg (α := ℝ) n]

end GsqgSingular.BareTangent
