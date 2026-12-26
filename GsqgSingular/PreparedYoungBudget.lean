/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetForcing
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-!
# Frequency cost of a compactly truncated analytic kernel

The horizontal derivatives of a product of an analytic function and a
dilated Gevrey-2 cutoff satisfy an estimate valid at every order. Optimizing
the order separately at each frequency retains the analytic exponent
1/8 and the Gevrey gain in the dilation. No analytic continuation of
the cutoff or deformation through its transition interval is used.
-/

noncomputable section
open Real Finset

namespace GsqgSingular.PreparedYoung

variable {A B d x v : ℝ}

theorem factorial_half (n : ℕ) : (n.factorial : ℝ) ≤ (((n:ℝ)+1)/2)^n := by
  let f : ℕ → ℝ := fun i => (i:ℝ)+1
  have hf : (∏ i ∈ range n, f i) = (n.factorial:ℝ) := by
    rw [← prod_range_add_one_eq_factorial]
    simp only [f,Nat.cast_prod,Nat.cast_add,Nat.cast_one]
  have hp (i : ℕ) (hi : i ∈ range n) :
      f i * f (n-1-i) ≤ (((n:ℝ)+1)/2)^2 := by
    have hl := mem_range.mp hi
    have he : f i + f (n-1-i) = (n:ℝ)+1 := by
      have hg : i+(n-1-i)+1 = n := by omega
      have hu : (i:ℝ)+↑(n-1-i)+1 = (n:ℝ) := by exact_mod_cast hg
      unfold f
      linarith
    rw [← he]
    nlinarith only [sq_nonneg (f i - f (n-1-i))]
  have h := prod_le_prod₀ (fun i _ => show 0 ≤ f i * f (n-1-i) by unfold f; positivity) hp
  rw [prod_mul_distrib,prod_range_reflect,hf,prod_const,card_range,← sq,
    ← pow_mul,Nat.mul_comm,pow_mul] at h
  exact le_of_sq_le_sq h (by positivity)

def topRate (B d : ℝ) (n : ℕ) : ℝ := max 4 (B*n/d)

def cost (B d : ℝ) (n : ℕ) : ℝ := ((n:ℝ)+1) * topRate B d n ^ n * n.factorial

theorem topRate_pos (B d : ℝ) (n : ℕ) : 0 < topRate B d n :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem cost_pos (B d : ℝ) (n : ℕ) : 0 < cost B d n := by
  have := topRate_pos B d n
  unfold cost
  positivity

theorem leibniz_cost (hB : 0 < B) (hd : 0 < d) {n i : ℕ} (hi : i ≤ n) :
    (n.choose i : ℝ) * ((B/d)^i * (i.factorial:ℝ)^2) *
      (4^(n-i) * ((n-i).factorial:ℝ)) ≤ topRate B d n ^ n * n.factorial := by
  have hid : (n.choose i:ℝ) * i.factorial * (n-i).factorial = n.factorial :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have hfac : (i.factorial:ℝ) ≤ (n:ℝ)^i := by
    exact_mod_cast (Nat.factorial_le_pow i).trans (Nat.pow_le_pow_left hi _)
  have hr : (B/d)^i * (i.factorial:ℝ) ≤ topRate B d n ^ i := by
    apply (mul_le_mul_of_nonneg_left hfac (by positivity : 0 ≤ (B/d)^i)).trans
    rw [← mul_pow,div_mul_eq_mul_div]
    exact pow_le_pow_left₀ (by positivity) (le_max_right _ _) _
  have h₄ : (4:ℝ)^(n-i) ≤ topRate B d n ^ (n-i) :=
    pow_le_pow_left₀ (by norm_num) (le_max_left _ _) _
  calc
    _ = ((B/d)^i * (i.factorial:ℝ) * 4^(n-i)) * n.factorial := by rw [← hid]; ring
    _ ≤ _ := by
      have h := mul_le_mul hr h₄ (by positivity) (by have := topRate_pos B d n; positivity)
      rw [← pow_add,Nat.add_sub_of_le hi] at h
      exact mul_le_mul_of_nonneg_right h (by positivity)

def decayRate (B : ℝ) : ℝ := (√(2*B))⁻¹

theorem decayRate_pos (hB : 0 < B) : 0 < decayRate B := by
  unfold decayRate
  positivity

def decay (c d x : ℝ) : ℝ := exp (-x/8) + exp (-c*√(d*x))

theorem decay_pos (c d x : ℝ) : 0 < decay c d x := by
  unfold decay
  positivity

theorem decay_eq (c d lam x : ℝ) :
    decay c d |lam*x| = PacketBudget.forcingPair c d lam x := rfl

private theorem exp_decay_factor (n : ℕ) :
    ((n:ℝ)+1) * (1/4:ℝ)^n ≤ 3 * exp (-(n:ℝ)) := by
  have hp := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/3 by norm_num) n
  have h₁ : (n:ℝ)+1 ≤ 3 * (4/3:ℝ)^n := by
    rw [show (1:ℝ)+1/3 = 4/3 by norm_num] at hp
    linarith only [hp]
  refine (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (1/4:ℝ)^n)).trans ?_
  rw [mul_assoc,← mul_pow,show (4/3:ℝ)*(1/4) = 3⁻¹ by norm_num,Real.exp_neg,
    show (n:ℝ) = n*1 by ring,Real.exp_natCast_mul,inv_pow]
  exact mul_le_mul_of_nonneg_left
    (inv_anti₀ (by positivity) (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _))
    (by norm_num)

private theorem cap_small (hB : 0 < B) (hd : 0 < d) (hx : 0 ≤ x)
    {n : ℕ} (hn : (n:ℝ)+1 ≤ min (x/8) (decayRate B*√(d*x))) :
    topRate B d n * (((n:ℝ)+1)/2) ≤ x/4 := by
  obtain ⟨hn₁,hn₂⟩ := le_min_iff.mp hn
  have h₂ := pow_le_pow_left₀ (by positivity) hn₂ 2
  rw [decayRate,inv_mul_eq_div,div_pow,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity),le_div_iff₀ (by positivity)] at h₂
  rw [topRate,max_mul_of_nonneg _ _ (by positivity)]
  refine max_le (by linarith only [hn₁]) ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ hd]
  nlinarith only [h₂, hB, mul_nonneg hB.le (Nat.cast_nonneg (α:=ℝ) n)]

theorem optimized_decay (hA : 0 ≤ A) (hB : 0 < B) (hd : 0 < d) (hx : 0 ≤ x)
    (h : ∀ n : ℕ, x^n * v ≤ A * cost B d n) :
    v ≤ A * (3 * exp 2) * decay (decayRate B) d x := by
  let y := min (x/8) (decayRate B*√(d*x))
  have he : exp (-y) ≤ decay (decayRate B) d x := by
    unfold y decay
    rcases le_total (x/8) (decayRate B*√(d*x)) with h₁|h₁
    · rw [min_eq_left h₁,← neg_div]
      exact le_add_of_nonneg_right (exp_pos _).le
    · rw [min_eq_right h₁,← neg_mul]
      exact le_add_of_nonneg_left (exp_pos _).le
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ A*(3*exp 2)))
  by_cases hy : 1 ≤ y
  · let n := ⌊y⌋₊ - 1
    have hy₁ : (n:ℝ)+1 ≤ y := by
      have hn : n+1 = ⌊y⌋₊ := Nat.sub_add_cancel ((Nat.one_le_floor_iff y).mpr hy)
      rw [← Nat.cast_one (R:=ℝ),← Nat.cast_add,hn]
      exact Nat.floor_le (by linarith)
    have hy₂ : y ≤ n+2 := by
      have hn : n+1 = ⌊y⌋₊ := Nat.sub_add_cancel ((Nat.one_le_floor_iff y).mpr hy)
      have hw := Nat.lt_floor_add_one y
      rw [← hn,Nat.cast_add,Nat.cast_one] at hw
      linarith
    have hx' : 0 < x := by linarith only [hy.trans (min_le_left _ _ : y ≤ x/8)]
    have hcost : cost B d n ≤ x^n * (3 * exp (-(n:ℝ))) := by
      have ht := topRate_pos B d n
      have hw := pow_le_pow_left₀ (by positivity) (cap_small hB hd hx hy₁) n
      rw [mul_pow,show x/4 = x*(1/4) by ring,mul_pow] at hw
      calc
        _ ≤ ((n:ℝ)+1) * topRate B d n^n * (((n:ℝ)+1)/2)^n :=
          mul_le_mul_of_nonneg_left (factorial_half n) (by positivity)
        _ ≤ ((n:ℝ)+1) * (x^n * (1/4:ℝ)^n) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hw (by positivity)
        _ ≤ _ := by
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (exp_decay_factor n) (by positivity)
    have hv : v ≤ A * (3 * exp (-(n:ℝ))) := by
      apply (mul_le_mul_iff_right₀ (pow_pos hx' n)).mp
      rw [mul_left_comm]
      exact (h n).trans (mul_le_mul_of_nonneg_left hcost hA)
    apply hv.trans
    rw [mul_assoc A (3 * exp 2),mul_assoc (3:ℝ),← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by linarith only [hy₂])) (by norm_num)) hA
  · have hv : v ≤ A := by simpa [cost] using h 0
    apply hv.trans
    rw [mul_assoc,mul_assoc,← Real.exp_add]
    exact le_mul_of_one_le_right hA
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_exp_iff.mpr (by linarith)))

end GsqgSingular.PreparedYoung
