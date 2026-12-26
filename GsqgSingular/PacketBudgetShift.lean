/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetTensor
public import GsqgSingular.GraphKernelShift

@[expose] public section

/-!
# Horizontal derivative count in the multilinear cutoff commutator

The output can spend m horizontal derivatives on the combined shift.
The free slot estimate spends one further P factor per cutoff. Both
costs are paid using the window of order a + m + 1 before taking the
single marked moment. No vertical derivative is used in this step.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped Finset

variable {ι : Type*} [Fintype ι] {ω Ω K ρ : ℝ}

theorem mult_pos (a : ℕ) (K ρ k : ℝ) : 0 < multiplier a K ρ k := by
  unfold multiplier
  positivity

omit [Fintype ι] in
theorem multiplier_sum (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (a : ℕ) (ξ : ι → ℝ) (s : Finset ι) :
    multiplier a K ρ (∑ i ∈ s, ξ i) ≤ ∏ i ∈ s, multiplier a K ρ (ξ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [multiplier,min_eq_left hK]
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi]
    exact (multiplier_submultiplicative hK hρ _ _ _).trans
      (mul_le_mul_of_nonneg_left ih (mult_pos _ _ _ _).le)

theorem scaled_order (hω : 0 ≤ ω) (hΩ : 1 ≤ Ω) (h : ω ≤ Ω)
    (a m : ℕ) (K ρ k : ℝ) :
    multiplier a K ρ k * P ω k ^ m ≤ Ω^m * multiplier (a+m) K ρ k := by
  have hw : P ω k ≤ Ω * (1+|k|) := by
    rw [mul_add,mul_one]
    exact add_le_add hΩ (mul_le_mul_of_nonneg_right h (abs_nonneg k))
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (P_nonneg hω k) hw m) (mult_pos _ _ _ _).le).trans_eq ?_
  rw [mul_pow,multiplier,multiplier,pow_add]
  ring

theorem shifted_order (hω : 0 ≤ ω) (hΩ : 1 ≤ Ω) (h : ω ≤ Ω)
    (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (a m : ℕ) (k : ℝ) (ξ : ι → ℝ) :
    multiplier a K ρ (k+∑ i, ξ i) * P ω (∑ i, ξ i)^m * (∏ i, P ω (ξ i)) ≤
      multiplier a K ρ k * Ω^(m + Fintype.card ι) * ∏ i, multiplier (a+m+1) K ρ (ξ i) := by
  have hΩ₀ := zero_le_one.trans hΩ
  have hp : 0 ≤ ∏ i, P ω (ξ i) := prod_nonneg fun _ _ => P_nonneg hω _
  have h₁ : multiplier a K ρ (k+∑ i, ξ i) * P ω (∑ i, ξ i)^m ≤
      multiplier a K ρ k * Ω^m * ∏ i, multiplier (a+m) K ρ (ξ i) := by
    refine (mul_le_mul_of_nonneg_right (multiplier_submultiplicative hK hρ a _ _)
      (pow_nonneg (P_nonneg hω _) _)).trans ?_
    rw [mul_assoc,mul_assoc (multiplier _ _ _ _) (Ω^m)]
    exact mul_le_mul_of_nonneg_left
      ((scaled_order hω hΩ h _ _ _ _ _).trans (mul_le_mul_of_nonneg_left
        (multiplier_sum hK hρ _ _ _) (pow_nonneg hΩ₀ _))) (mult_pos _ _ _ _).le
  have h₂ : (∏ i, multiplier (a+m) K ρ (ξ i)) * (∏ i, P ω (ξ i)) ≤
      (Ω ^ Fintype.card ι) * ∏ i, multiplier (a+m+1) K ρ (ξ i) := by
    rw [← prod_mul_distrib,← card_univ (α := ι),← prod_const,← prod_mul_distrib]
    refine prod_le_prod₀ (fun i _ => mul_nonneg (mult_pos _ _ _ _).le (P_nonneg hω _))
      (fun i _ => ?_)
    simpa only [pow_one] using scaled_order hω hΩ h (a+m) 1 K ρ (ξ i)
  refine (mul_le_mul_of_nonneg_right h₁ hp).trans ?_
  rw [mul_assoc (_ * Ω^m),pow_add,← mul_assoc (multiplier _ _ _ k) (Ω^m),
    mul_assoc (_ * Ω^m)]
  exact mul_le_mul_of_nonneg_left h₂ (mul_nonneg (mult_pos _ _ _ _).le (pow_nonneg hΩ₀ _))

def jointShift (G : Grid) (v : ι → ℤ) : ι → ℝ := fun i => G.freq (v i)

def jointCoefficient (C : ℤ → ℂ) (j : ι → ℕ) (v : ι → ℤ) : ℂ :=
  ∏ i, maskPower C (j i) (v i)

theorem window_factor (hω : 0 ≤ ω) (hΩ : 1 ≤ Ω) (h : ω ≤ Ω)
    (hK : 0 ≤ K) (hρ : 0 ≤ ρ) {d : ℝ} (hd : 1 ≤ d)
    (a m : ℕ) (k : ℝ) (G : Grid) (C : ℤ → ℂ) (j : ι → ℕ) (v : ι → ℤ) :
    let ξ := jointShift G v
    multiplier a K ρ (k+∑ i, ξ i) * ‖jointCoefficient C j v‖ *
      P ω (∑ i, ξ i)^m * GraphKernel.shiftPrice ω d ξ ≤
    multiplier a K ρ k * Ω^(m + Fintype.card ι) * (d*ω) *
      shiftMoment G (shiftWindows G (a+m+1) K ρ C j) v := by
  intro ξ
  have h₀ := zero_le_one.trans hd
  have h₁ : 0 ≤ (∑ i, d*ω*|ξ i|) * ‖jointCoefficient C j v‖ :=
    mul_nonneg (sum_nonneg fun i _ => by positivity) (norm_nonneg _)
  have h₂ := mul_le_mul_of_nonneg_right (shifted_order hω hΩ h hK hρ a m k ξ) h₁
  rw [← mul_sum,jointCoefficient,norm_prod] at h₂
  simp only [shiftMoment,shiftWindows,windowCost,gridWeight,prod_mul_distrib,
    GraphKernel.shiftPrice,← mul_sum,jointCoefficient,norm_prod]
  unfold ξ jointShift at h₂ ⊢
  convert h₂ using 1 <;> ring

end GsqgSingular.PacketBudget
