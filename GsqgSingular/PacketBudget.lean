/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LadderLink
public import GsqgSingular.WaveClockScales
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# A finite packet iteration with discarded frequencies

The retained error is measured in a weighted source norm. Discarded
frequencies need only be small in a physical norm. In particular the
discarded part is never added back to the next source. Each step may
use a Lipschitz bound that requires both iterates to lie in the ball.
-/

noncomputable section
namespace GsqgSingular.PacketBudget

open Real Filter StripTimes

def rounds (M : ℝ) : ℕ := ⌈100000 * M⌉₊

theorem rounds_ge (M : ℝ) : 100000 * M ≤ rounds M := Nat.le_ceil _

theorem rounds_le {M : ℝ} (hM : 1 ≤ M) : (rounds M : ℝ) + 4 ≤ 100005 * M := by
  have h := Nat.ceil_lt_add_one (show 0 ≤ 100000 * M by linarith)
  unfold rounds
  linarith

/-- Bookkeeping for the localized primitive, in any additive group. -/
theorem discarded_identity {E : Type*} [AddCommGroup E]
    {R F D : ℕ → E} {n : ℕ} (h₀ : R 0 = F 0)
    (hstep : ∀ i < n, R (i+1) - R i = F (i+1) - F i + D i) :
    R n = F n + ∑ i ∈ Finset.range n, D i := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Finset.sum_range_succ, ← sub_add_cancel (R (n+1)) (R n),
      hstep _ (Nat.lt_succ_self _), ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))]
    abel

/-- The norm of the total physical error from the exact residual identity. -/
theorem physical_residual {E : Type*} [NormedAddCommGroup E]
    {R F D : ℕ → E} {n : ℕ} {S T : ℝ} {f : ℕ → ℝ}
    (h₀ : R 0 = F 0)
    (hstep : ∀ i < n, R (i+1) - R i = F (i+1) - F i + D i)
    (hF : ‖F n‖ ≤ S * f n) (hD : ∀ i < n, ‖D i‖ ≤ T * f i) :
    ‖R n‖ ≤ S * f n + T * ∑ i ∈ Finset.range n, f i := by
  rw [discarded_identity h₀ hstep, Finset.mul_sum]
  exact (norm_add_le _ _).trans (add_le_add hF ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i hi => hD i (Finset.mem_range.mp hi))))

/-- A bound at each step and over all its predecessors, with no factor
proportional to the number of solves. The next correction estimate is
available before one invokes the two-point Lipschitz bound. -/
theorem iteration {C u R : ℝ} {n : ℕ} {f z : ℕ → ℝ}
    (hC : 0 ≤ C) (hball : 2*C*u ≤ R) (hz : z 0 ≤ 0)
    (hf : ∀ i ≤ n, 0 ≤ f i) (h₀ : f 0 ≤ u)
    (hinc : ∀ i < n, z i ≤ R → z (i+1) ≤ z i + C * f i)
    (hdec : ∀ i < n, z i ≤ R → z (i+1) ≤ R → f (i+1) ≤ f i / 2) :
    ∀ i ≤ n, z i ≤ R ∧ f i ≤ (1/2:ℝ)^i * u ∧
      (∑ k ∈ Finset.range i, f k) + 2*f i ≤ 2*u ∧
      z i ≤ C * ∑ k ∈ Finset.range i, f k := by
  intro i
  induction i with
  | zero =>
    intro _
    have hu := (hf 0 (Nat.zero_le _)).trans h₀
    have hR := (show 0 ≤ 2*C*u by positivity).trans hball
    simp only [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, zero_add, mul_zero]
    exact ⟨hz.trans hR, h₀, by linarith, hz⟩
  | succ i ih =>
    intro hi
    have hi' : i < n := hi
    obtain ⟨hzi, hfi, hsum, hzb⟩ := ih hi'.le
    have hi₀ := hf i hi'.le
    have hz' : z (i+1) ≤ C * ∑ k ∈ Finset.range (i+1), f k := by
      rw [Finset.sum_range_succ, mul_add]
      exact (hinc i hi' hzi).trans (add_le_add hzb le_rfl)
    have hnext : z (i+1) ≤ R := by
      refine hz'.trans ?_
      rw [Finset.sum_range_succ]
      have h := mul_le_mul_of_nonneg_left
        (show (∑ k ∈ Finset.range i, f k) + f i ≤ 2*u by linarith) hC
      exact h.trans (by linarith)
    have h := hdec i hi' hzi hnext
    refine ⟨hnext, h.trans ?_, ?_, hz'⟩
    · rw [pow_succ]
      linarith
    · rw [Finset.sum_range_succ]
      linarith

/-- The constant 0.61 suffices in the count of 100000 solves per unit. -/
theorem log_two : (61:ℝ)/100 ≤ log 2 := by
  have h : log 2 = log (5/4) + log (5/4) + log (32/25) := by
    rw [← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h₁ := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 5/4)
  have h₂ := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 32/25)
  norm_num at h₁ h₂
  linarith

theorem rounds_decay (M : ℝ) :
    (1/2:ℝ) ^ rounds M ≤ exp (-61000 * M) := by
  rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _), Real.log_pow, Real.log_exp,
    Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub, mul_neg]
  have h := mul_le_mul (rounds_ge M) log_two (by norm_num)
    (Nat.cast_nonneg (α := ℝ) (rounds M))
  linarith

theorem projection_decay {M ρ : ℝ} (hM : 0 ≤ M) (hρ : 122000 ≤ ρ*M) :
    exp (-ρ * M^2 / 2) ≤ exp (-61000 * M) := by
  rw [Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hρ hM]

/-- A quantitative terminal error with the physical and source norms
kept separate. The common loss S includes the cost of fixed derivatives. -/
theorem terminal_error {M ρ S f s E : ℝ} (hM : 1 ≤ M)
    (hρ : 122000 ≤ ρ*M) (hS : 0 ≤ S) (hcost : S ≤ exp (500*M))
    (hf : f ≤ (1/2:ℝ)^rounds M) (hs : s ≤ 2)
    (hE : E ≤ S * f + S * exp (-ρ * M^2 / 2) * s) :
    E ≤ exp (-60000 * M) := by
  have hm : 0 ≤ M := zero_le_one.trans hM
  have h₁ := mul_le_mul_of_nonneg_left (hf.trans (rounds_decay M)) hS
  have h₂ := mul_le_mul_of_nonneg_left (projection_decay hm hρ) hS
  have h₃ := mul_le_mul_of_nonneg_left hs (mul_nonneg hS (exp_pos (-ρ*M^2/2)).le)
  have h₄ : 3 ≤ exp (500*M) := by
    linarith only [Real.add_one_le_exp (500*M),hM]
  calc
    E ≤ 3 * S * exp (-61000*M) := by linarith only [hE,h₁,h₂,h₃]
    _ ≤ exp (500*M) * exp (500*M) * exp (-61000*M) :=
      mul_le_mul_of_nonneg_right (mul_le_mul h₄ hcost hS (exp_pos _).le) (exp_pos _).le
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- One transition for the compact construction. The assumptions on the
step are inequalities between actual norms, so earlier discarded errors
cannot contribute to the next retained source. -/
theorem compact_transition {M ρ S C u R E : ℝ} {f z : ℕ → ℝ}
    (hM : 1 ≤ M) (hρ : 122000 ≤ ρ*M)
    (hS : 0 ≤ S) (hcost : S ≤ exp (500*M))
    (hC : 0 ≤ C) (hball : 2*C*u ≤ R) (hu : u ≤ 1)
    (hz : z 0 ≤ 0) (hf : ∀ i ≤ rounds M, 0 ≤ f i) (h₀ : f 0 ≤ u)
    (hinc : ∀ i < rounds M, z i ≤ R → z (i+1) ≤ z i + C * f i)
    (hdec : ∀ i < rounds M, z i ≤ R → z (i+1) ≤ R → f (i+1) ≤ f i / 2)
    (hE : E ≤ S * f (rounds M) +
        S * exp (-ρ * M^2 / 2) * ∑ i ∈ Finset.range (rounds M), f i) :
    (∀ i ≤ rounds M, z i ≤ R ∧ f i ≤ (1/2:ℝ)^i * u ∧
      (∑ k ∈ Finset.range i, f k) + 2*f i ≤ 2*u ∧
      z i ≤ C * ∑ k ∈ Finset.range i, f k) ∧
    E ≤ exp (-60000 * M) := by
  have h := iteration hC hball hz hf h₀ hinc hdec
  obtain ⟨_, h₁, h₂, _⟩ := h _ le_rfl
  exact ⟨h, terminal_error hM hρ hS hcost (h₁.trans (mul_le_of_le_one_right
    (by positivity) hu)) (by linarith only [h₂,hu,hf _ le_rfl]) hE⟩

end GsqgSingular.PacketBudget
