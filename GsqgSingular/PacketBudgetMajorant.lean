/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetPolynomial
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

/-!
# Regrouping the potential series by amplitude degree

Index n denotes arity n+2. The contribution at degree j vanishes
outside n+2 ≤ j ≤ p(n+2). This gives finite rows and finite columns.
Summability of the full array precedes interchange of the sums.
-/

noncomputable section
namespace GsqgSingular.PacketBudget

open Real Filter Finset

def rowCost (p m : ℕ) (C : ℝ) := C * (1+2*(p:ℝ)) * 3^m
def majorant (p m : ℕ) (C T : ℝ) := rowCost p m C * T^2 * markedMoment (m+1)
def column (a : ℕ → ℕ → ℝ) (j : ℕ) := ∑ n ∈ range (j+1), a n j
def weighted (B : ℝ) (v : ℕ → ℝ) (j : ℕ) := (1+(j:ℝ))*B^j * v j
def inDegrees (p : ℕ) (a : ℕ → ℕ → ℝ) : Prop :=
  ∀ n j, a n j ≠ 0 → n+2 ≤ j ∧ j ≤ p*(n+2)

theorem majorant_nonneg (p m : ℕ) {C : ℝ} (hC : 0 ≤ C) (T : ℝ) :
    0 ≤ majorant p m C T :=
  mul_nonneg (by unfold rowCost; positivity) (marked_nonneg _)

theorem row_bound {a : ℕ → ℕ → ℝ} {μ B T C : ℝ} {p m : ℕ}
    (hμ : 0 ≤ μ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hT : 0 ≤ T)
    (ha : ∀ n j, 0 ≤ a n j) (n : ℕ)
    (hb : ∑ j ∈ range (p*(n+2)+1), (B*μ)^j * a n j ≤
      C * ((n:ℝ)+3)^m * (T*μ)^(n+2)) :
    ∑ j ∈ range (p*(n+2)+1), μ^j * weighted B (a n) j ≤
      rowCost p m C * ((n:ℝ)+1)^(m+1) * (T*μ)^(n+2) := by
  let U := (1+2*(p:ℝ))*((n:ℝ)+1)
  have hU : 0 ≤ U := by unfold U; positivity
  have hg : ((n:ℝ)+3)^m ≤ (3*((n:ℝ)+1))^m :=
    pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n]) _
  calc
    _ ≤ U * ∑ j ∈ range (p*(n+2)+1), (B*μ)^j * a n j := by
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      have h₁ : j ≤ p*(n+2) := Nat.le_of_lt_succ (mem_range.mp hj)
      have h₂ : (j:ℝ) ≤ (p:ℝ)*((n:ℝ)+2) := by exact_mod_cast h₁
      have h₃ : 1+(j:ℝ) ≤ U := by
        unfold U
        nlinarith [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) p]
      have h₄ := mul_le_mul_of_nonneg_right h₃
        (mul_nonneg (by positivity : 0 ≤ (B*μ)^j) (ha n j))
      rw [weighted,mul_pow]
      rw [mul_pow] at h₄
      linarith only [h₄]
    _ ≤ U * (C * (3*((n:ℝ)+1))^m * (T*μ)^(n+2)) :=
      mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hg hC) (by positivity))) hU
    _ = _ := by unfold U rowCost; rw [mul_pow,pow_succ]; ring

theorem regroup {a : ℕ → ℕ → ℝ} {μ B T C : ℝ} {p m : ℕ}
    (hμ : 0 ≤ μ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hs : T*μ ≤ 1/2) (ha : ∀ n j, 0 ≤ a n j) (hsupp : inDegrees p a)
    (hb : ∀ n, ∑ j ∈ range (p*(n+2)+1), (B*μ)^j * a n j ≤
      C * ((n:ℝ)+3)^m * (T*μ)^(n+2)) :
    Summable (fun j => μ^j * weighted B (column a) j) ∧
    ∑' j, μ^j * weighted B (column a) j ≤ majorant p m C T * μ^2 := by
  let f (n j : ℕ) := μ^j * weighted B (a n) j
  have h₀ (n j : ℕ) : 0 ≤ f n j := by
    have := ha n j
    unfold f weighted
    positivity
  have hout (n j : ℕ) (h : j ∉ range (p*(n+2)+1)) : f n j = 0 := by
    have hz : a n j = 0 := by
      by_contra he
      exact h (mem_range.mpr (Nat.lt_succ_of_le (hsupp n j he).2))
    simp [f,weighted,hz]
  have hn (n : ℕ) :
      ∑' j, f n j ≤ rowCost p m C * ((n:ℝ)+1)^(m+1) * (T*μ)^(n+2) := by
    rw [tsum_eq_sum (hout n)]
    exact row_bound hμ hB hC hT ha n (hb n)
  obtain ⟨hr,hv⟩ := marked_series (m+1) (by unfold rowCost; positivity : 0 ≤ rowCost p m C)
    (fun n => tsum_nonneg (h₀ n)) (mul_nonneg hT hμ) hs hn
  have hw : Summable (Function.uncurry f) :=
    (summable_prod_of_nonneg (f := Function.uncurry f) (fun x => h₀ x.1 x.2)).mpr
      ⟨fun n => summable_of_ne_finset_zero (hout n),hr⟩
  have he (j : ℕ) : ∑' n, f n j = μ^j * weighted B (column a) j := by
    rw [tsum_eq_sum (s := range (j+1))]
    · simp only [f,weighted,column,mul_sum]
    · intro n h
      have hz : a n j = 0 := by
        by_contra hx
        have := (hsupp n j hx).1
        exact h (mem_range.mpr (by omega))
      simp [f,weighted,hz]
  have hc : (fun j => μ^j * weighted B (column a) j) = fun j => ∑' n, f n j :=
    funext fun j => (he j).symm
  rw [hc,hw.tsum_comm]
  exact ⟨hw.prod_symm.prod,hv⟩

/-- Both the unmarked and time-differentiated remainders are covered
by the factor 1+j. The bound is uniform down to r=0. -/
theorem polynomial_defect {a : ℕ → ℕ → ℝ} {L B T C : ℝ} {p m : ℕ}
    (hL : 1 ≤ L) (hp : 1 ≤ p) (hB : 0 ≤ B) (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hs : T*L^(-40:ℝ) ≤ 1/2) (ha : ∀ n j, 0 ≤ a n j) (hsupp : inDegrees p a)
    (hb : ∀ n, ∑ j ∈ range (p*(n+2)+1), (B*L^(-40:ℝ))^j * a n j ≤
      C * ((n:ℝ)+3)^m * (T*L^(-40:ℝ))^(n+2))
    {r : ℝ} (hr : 0 ≤ r) (hr₀ : r ≤ L^(-78:ℝ)) :
    Summable (fun i => r^(i+(p+1)) * weighted B (column a) (i+(p+1))) ∧
    ∑' i, r^(i+(p+1)) * weighted B (column a) (i+(p+1)) ≤
      majorant p m C T * r^2 * L ^ defect p := by
  have hμ := (Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) (-40:ℝ)).le
  obtain ⟨h₁,h₂⟩ := regroup hμ hB hC hT hs ha hsupp hb
  have hh (j : ℕ) : 0 ≤ weighted B (column a) j :=
    mul_nonneg (by positivity) (sum_nonneg fun n _ => ha n j)
  exact carrier_tail hp hL hr hr₀ (majorant_nonneg p m hC T) hh h₁ h₂
end GsqgSingular.PacketBudget
