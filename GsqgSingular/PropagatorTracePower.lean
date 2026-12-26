module

public import GsqgSingular.PropagatorSpeed

@[expose] public section

/-! # A uniform early cutoff and trace exponent

The slope integral, or frequency times duration in the unweighted
case, is bounded by Q^j. The same choice of cutoff absorbs the top
derivative for every smaller loss and controls the price for the
remaining derivatives. Only the inequality α < 2 enters here.
-/

noncomputable section
namespace GsqgSingular.Propagator.StripProfile

open Set

variable {A C Q R α δ : ℝ} {n j : ℕ}

def traceOrder (α : ℝ) (n j : ℕ) := ⌈((n+1+j+1:ℕ):ℝ) / (2-α)⌉₊

def traceCutoff (α : ℝ) (n j : ℕ) (Q : ℝ) := 1 / Q^(traceOrder α n j)

def traceExponent (α : ℝ) (n j : ℕ) := 3*n + traceOrder α n j + j + 7

private theorem prod_bound (hx : A ∈ Icc 0 (Q^n)) (hy : C ∈ Icc 0 (Q^j)) :
    A*C ∈ Icc 0 (Q^(n+j)) := by
  rw [pow_add]
  exact ⟨mul_nonneg hx.1 hy.1,mul_le_mul hx.2 hy.2 hy.1 (hx.1.trans hx.2)⟩

private theorem sum_bound (hQ : 2 ≤ Q) (hx : A ∈ Icc 0 (Q^n)) (hy : C ∈ Icc 0 (Q^j)) :
    A+C ∈ Icc 0 (Q^(n+j+1)) := by
  have hq : 1 ≤ Q := by linarith
  have h₁ := hx.2.trans (pow_le_pow_right₀ hq (Nat.le_add_right n j))
  have h₂ := hy.2.trans (pow_le_pow_right₀ hq (Nat.le_add_left j n))
  refine ⟨add_nonneg hx.1 hy.1,?_⟩
  rw [pow_succ]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hQ (hx.1.trans h₁)]

theorem trace_decay (n j : ℕ) (hα : α < 2) (hQ : 1 ≤ Q) :
    traceCutoff α n j Q ^ (2-α) ≤ 1 / Q^(n+1+j+1) := by
  have hq := zero_lt_one.trans_le hQ
  have hβ := sub_pos.mpr hα
  have hp : ((n+1+j+1:ℕ):ℝ) / (2-α) ≤ (traceOrder α n j:ℝ) := Nat.le_ceil _
  rw [traceCutoff,one_div,Real.inv_rpow (by positivity),← one_div]
  apply one_div_le_one_div_of_le (pow_pos hq _)
  rw [← Real.rpow_natCast_mul hq.le,← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hQ ((div_le_iff₀ hβ).mp hp)

theorem trace_cost (n j : ℕ) (hα : α < 2) (hQ : 4 ≤ Q)
    (hA : A ∈ Icc 0 (Q^n)) (hC : C ∈ Icc 0 Q) (hR : R ∈ Icc 0 (Q^j)) :
    let δ := traceCutoff α n j Q
    δ ∈ Ioc 0 1 ∧ A*C*δ^(2-α)*R ≤ 1/2 ∧ 0 ≤ earlyCost α A C δ ∧
      3 + 2*earlyCost α A C δ*R ≤ Q^(traceExponent α n j) := by
  intro δ
  have hq : 1 ≤ Q := by linarith only [hQ]
  have hq₀ := zero_lt_one.trans_le hq
  have hq₂ : 2 ≤ Q := by linarith only [hQ]
  have hδ : δ ∈ Ioc 0 1 :=
    ⟨by unfold δ traceCutoff; positivity,
      (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hq)).trans_eq one_div_one⟩
  have hac := prod_bound hA (show C ∈ Icc 0 (Q^1) by simpa using hC)
  refine ⟨hδ,?_,?_⟩
  · rw [mul_right_comm (A*C)]
    refine (mul_le_mul (prod_bound hac hR).2 (trace_decay n j hα hq)
      (Real.rpow_nonneg hδ.1.le _) (by positivity)).trans ?_
    rw [pow_succ Q (n+1+j),mul_one_div,
      div_mul_eq_div_div,div_self (ne_of_gt (pow_pos hq₀ _))]
    exact one_div_le_one_div_of_le zero_lt_two hq₂
  · have hx : δ^(2-α-1) ∈ Icc 0 (Q^traceOrder α n j) := by
      refine ⟨Real.rpow_nonneg hδ.1.le _,?_⟩
      have hβ : (-1:ℝ) ≤ 2-α-1 := by linarith
      refine (Real.rpow_le_rpow_of_exponent_ge hδ.1 hδ.2 hβ).trans_eq ?_
      rw [Real.rpow_neg_one]
      simp [δ,traceCutoff]
    have h₁ : (1:ℝ) ∈ Icc 0 (Q^0) := by simp
    have h₂ : (2:ℝ) ∈ Icc 0 (Q^1) := by rw [pow_one]; exact ⟨zero_le_two,hq₂⟩
    have h₃ : (3:ℝ) ∈ Icc 0 (Q^1) := by rw [pow_one]; constructor <;> linarith
    have hE := sum_bound hq₂ hA (prod_bound hac (sum_bound hq₂ (sum_bound hq₂ h₁ hA) hx))
    have h := sum_bound hq₂ h₃ (prod_bound (prod_bound h₂ hE) hR)
    refine ⟨hE.1,h.2.trans_eq ?_⟩
    unfold traceExponent
    congr 1
    omega

end GsqgSingular.Propagator.StripProfile
