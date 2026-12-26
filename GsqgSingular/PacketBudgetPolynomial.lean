/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetCarrier
public import GsqgSingular.PacketBudgetGeometry
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-!
# Degree bookkeeping for the finite carrier

An input with horizontal frequency of absolute value at least two
saves a factor of μ. For an output in the fundamental harmonic the
resolvent uses two inverse powers. In a quadratic interaction with
this output one input must carry the extra saving. At higher degrees
the number of factors already gives enough powers.
-/

noncomputable section
namespace GsqgSingular.PacketBudget

open Real Filter Finset

def spent (j : ℕ) (k : ℤ) : ℕ := if |k| = 1 then j-1 else j-2
def inverseLoss (k : ℤ) : ℕ := if |k| = 1 then 2 else 0

/-- The sum of all inverse powers is bounded by the output allowance.
No zero mode of a primitive is used as a differentiated input. -/
theorem degree_count {n : ℕ} {j : ℕ → ℕ} {k : ℕ → ℤ} (hn : 2 ≤ n)
    (hk : ∀ i < n, k i ≠ 0) (hj : ∀ i < n, |k i| ≤ (j i:ℤ)) :
    inverseLoss (∑ i ∈ range n, k i) + ∑ i ∈ range n, spent (j i) (k i) ≤
      spent (∑ i ∈ range n, j i) (∑ i ∈ range n, k i) := by
  have hj₀ (i : ℕ) (hi : i < n) : 0 < j i := by
    have h := hj i hi
    rw [abs_eq_max_neg] at h
    specialize hk i hi
    omega
  have hs : (∑ i ∈ range n, spent (j i) (k i)) + n ≤ ∑ i ∈ range n, j i := by
    have h (i : ℕ) (hi : i ∈ range n) : spent (j i) (k i) + 1 ≤ j i := by
      have h₁ := hj₀ i (mem_range.mp hi)
      unfold spent
      split <;> omega
    simpa [sum_add_distrib] using sum_le_sum h
  by_cases he : |∑ i ∈ range n, k i| = 1
  · rw [inverseLoss, ite_eq_left he, spent, ite_eq_left he]
    rcases eq_or_lt_of_le hn with rfl|hlt
    · simp only [sum_range_succ,sum_range_zero,zero_add] at he ⊢
      have h' := quadratic_input (hk 0 (by decide)) (hk 1 (by decide)) he
      have h₀ := hj 0 (by decide)
      have h₁ := hj 1 (by decide)
      have hj₀' := hj₀ 0 (by decide)
      have hj₁' := hj₀ 1 (by decide)
      unfold spent
      split_ifs <;> omega
    · omega
  · rw [inverseLoss, ite_eq_right he, spent, ite_eq_right he]
    omega

/-- Apply the degree bound to arbitrary nonnegative coefficient
majorants and an actual product over the multilinear inputs. -/
theorem product_loss {n : ℕ} {j : ℕ → ℕ} {k : ℕ → ℤ} {A F : ℕ → ℝ}
    {μ : ℝ} (hμ : 0 < μ) (hu : μ ≤ 1) (hn : 2 ≤ n)
    (hk : ∀ i < n, k i ≠ 0) (hj : ∀ i < n, |k i| ≤ (j i:ℤ))
    (hA : ∀ i < n, 0 ≤ A i) (hp : ∀ i < n, 0 ≤ F i)
    (hF : ∀ i < n, F i ≤ A i * μ⁻¹ ^ spent (j i) (k i)) :
    μ⁻¹ ^ inverseLoss (∑ i ∈ range n, k i) * ∏ i ∈ range n, F i ≤
      (∏ i ∈ range n, A i) *
        μ⁻¹ ^ spent (∑ i ∈ range n, j i) (∑ i ∈ range n, k i) := by
  have h₀ : 1 ≤ μ⁻¹ := one_le_inv₀ hμ |>.mpr hu
  have h₁ := pow_le_pow_right₀ h₀ (degree_count hn hk hj)
  have h₂ := Finset.prod_le_prod₀ (s := range n) (fun i hi => hp i (mem_range.mp hi))
    (fun i hi => hF i (mem_range.mp hi))
  rw [prod_mul_distrib,prod_pow_eq_pow_sum] at h₂
  refine (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans ?_
  rw [mul_left_comm, ← pow_add]
  exact mul_le_mul_of_nonneg_left h₁ (prod_nonneg fun i hi => hA i (mem_range.mp hi))

/-- The constant here is a finite sum, with no growth assumption on
the coefficient bounds beyond the chosen degree. -/
theorem polynomial_input {μ B : ℝ} {a C : ℕ → ℝ} (p : ℕ) (hμ : 0 < μ)
    (hB : 0 ≤ B) (h : ∀ n < p, a (n+1) ≤ C (n+1) * μ⁻¹ ^ n) :
    ∑ n ∈ range p, (B*μ)^(n+1) * a (n+1) ≤
      μ * ∑ n ∈ range p, B^(n+1) * C (n+1) := by
  rw [mul_sum]
  refine sum_le_sum fun n hn => (mul_le_mul_of_nonneg_left
    (h n (mem_range.mp hn)) (by positivity : 0 ≤ (B*μ)^(n+1))).trans_eq ?_
  rw [mul_pow,pow_succ μ,inv_pow]
  field_simp

def markedMoment (m : ℕ) : ℝ :=
  ∑' n : ℕ, ((n:ℝ)+1)^m * (1/2:ℝ)^n

theorem marked_summable (m : ℕ) :
    Summable (fun n : ℕ => ((n:ℝ)+1)^m * (1/2:ℝ)^n) := by
  have h := (summable_nat_add_iff 1).mpr
    (summable_pow_mul_geometric_of_norm_lt_one m (r := (1/2:ℝ)) (by norm_num))
  refine (h.mul_left 2).congr fun n => ?_
  simp only [Nat.cast_add,Nat.cast_one,pow_succ]
  ring

theorem marked_nonneg (m : ℕ) : 0 ≤ markedMoment m :=
  tsum_nonneg fun _ => by positivity

/-- All derivative orders can use the same smallness threshold. The
constant after summation depends on the order. The index n denotes
multilinear degree n+2, so the radius supplies two uncancelled powers. -/
theorem marked_series {A μ C : ℝ} {a : ℕ → ℝ} (m : ℕ)
    (hC : 0 ≤ C) (ha : ∀ n, 0 ≤ a n) (hp : 0 ≤ A*μ) (hs : A*μ ≤ 1/2)
    (h : ∀ n, a n ≤ C * ((n:ℝ)+1)^m * (A*μ)^(n+2)) :
    Summable a ∧ ∑' n, a n ≤ (C*A^2*markedMoment m) * μ^2 := by
  have hm (n : ℕ) :
      a n ≤ (C*(A*μ)^2) * (((n:ℝ)+1)^m * (1/2:ℝ)^n) := by
    refine (h n).trans ?_
    rw [pow_add]
    calc
      _ = (C*(A*μ)^2) * (((n:ℝ)+1)^m * (A*μ)^n) := by ring
      _ ≤ _ := by gcongr
  have ht := (marked_summable m).mul_left (C*(A*μ)^2)
  have hw := Summable.of_nonneg_of_le ha hm ht
  refine ⟨hw, (hw.tsum_le_tsum hm ht).trans_eq ?_⟩
  rw [tsum_mul_left,markedMoment]
  ring

theorem common_marked_threshold {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ L : ℝ in atTop, ∀ (m : ℕ) (C : ℝ) (a : ℕ → ℝ),
    0 ≤ C → (∀ n, 0 ≤ a n) →
    (∀ n, a n ≤ C * ((n:ℝ)+1)^m * (A*L^(-40:ℝ))^(n+2)) →
    Summable a ∧ ∑' n, a n ≤ (C*A^2*markedMoment m) * (L^(-40:ℝ))^2 := by
  filter_upwards [eventually_gt_atTop 0, power_small A
    (by norm_num : (-40:ℝ)<0) (by norm_num : (0:ℝ)<1/2)]
    with L hL h m C a hC ha he
  rw [Real.rpow_zero,mul_one] at h
  exact marked_series m hC ha (mul_nonneg hA (Real.rpow_pos_of_pos hL _).le) h he

theorem degree_count_fin {n : ℕ} {v : Fin n → ℕ × ℤ} (hn : 2 ≤ n)
    (hk : ∀ i, (v i).2 ≠ 0) (hj : ∀ i, |(v i).2| ≤ ((v i).1:ℤ)) :
    inverseLoss (∑ i, (v i).2) + ∑ i, spent (v i).1 (v i).2 ≤
      spent (∑ i, (v i).1) (∑ i, (v i).2) := by
  have hj₀ (i : Fin n) : 0 < (v i).1 := by
    have h := hj i
    rw [abs_eq_max_neg] at h
    specialize hk i
    omega
  have hs : (∑ i, spent (v i).1 (v i).2) + n ≤ ∑ i, (v i).1 := by
    have h (i : Fin n) (_hi : i ∈ univ) : spent (v i).1 (v i).2 + 1 ≤ (v i).1 := by
      have h₁ := hj₀ i
      unfold spent
      split <;> omega
    simpa [sum_add_distrib] using sum_le_sum h
  by_cases he : |∑ i, (v i).2| = 1
  · rw [inverseLoss, ite_eq_left he, spent, ite_eq_left he]
    rcases eq_or_lt_of_le hn with rfl|hlt
    · simp only [Fin.sum_univ_two] at he ⊢
      have h' := quadratic_input (hk 0) (hk 1) he
      have h₀ := hj 0
      have h₁ := hj 1
      have hj₀' := hj₀ 0
      have hj₁' := hj₀ 1
      unfold spent
      split_ifs <;> omega
    · omega
  · rw [inverseLoss, ite_eq_right he, spent, ite_eq_right he]
    omega

/-- Apply the degree bound to arbitrary nonnegative coefficient
majorants and an actual product over the multilinear inputs. -/
theorem product_loss_fin {n : ℕ} {v : Fin n → ℕ × ℤ} {A F : Fin n → ℝ}
    {μ : ℝ} (hμ : 0 < μ) (hu : μ ≤ 1) (hn : 2 ≤ n)
    (hk : ∀ i, (v i).2 ≠ 0) (hj : ∀ i, |(v i).2| ≤ ((v i).1:ℤ))
    (hA : ∀ i, 0 ≤ A i) (hp : ∀ i, 0 ≤ F i)
    (hF : ∀ i, F i ≤ A i * μ⁻¹ ^ spent (v i).1 (v i).2) :
    μ⁻¹ ^ inverseLoss (∑ i, (v i).2) * ∏ i, F i ≤
      (∏ i, A i) *
        μ⁻¹ ^ spent (∑ i, (v i).1) (∑ i, (v i).2) := by
  have h₀ : 1 ≤ μ⁻¹ := one_le_inv₀ hμ |>.mpr hu
  have h₁ := pow_le_pow_right₀ h₀ (degree_count_fin hn hk hj)
  have h₂ := Finset.prod_le_prod₀ (s := univ) (fun i _ => hp i)
    (fun i _ => hF i)
  rw [prod_mul_distrib,prod_pow_eq_pow_sum] at h₂
  refine (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans ?_
  rw [mul_left_comm, ← pow_add]
  exact mul_le_mul_of_nonneg_left h₁ (prod_nonneg fun i _ => hA i)
end GsqgSingular.PacketBudget
