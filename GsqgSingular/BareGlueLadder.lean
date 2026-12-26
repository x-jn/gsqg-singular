/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyMixed

@[expose] public section

/-!
# The localized comparison on nested moving squares
-/

noncomputable section
open Set Real
open scoped Topology
namespace GsqgSingular.BareGlue

variable {μ S M t : ℝ} {n i : ℕ} {E : ℕ → ℝ → ℝ}

def gain (μ : ℝ) := μ*exp 9+1

def ceiling (μ M : ℝ) (i : ℕ) (s : ℝ) := exp (2*M - 9*i + gain μ*s)

theorem gain_pos (hμ : 0 ≤ μ) : 0 < gain μ := by
  unfold gain
  positivity

theorem ceiling_succ (μ M : ℝ) (i : ℕ) (t : ℝ) :
    ceiling μ M i t = exp 9 * ceiling μ M (i+1) t := by
  unfold ceiling
  rw [← exp_add]
  congr 1
  push_cast
  ring

theorem ceiling_floor (hμ : 0 ≤ μ) (hM : 5 ≤ M) (ht : 0 ≤ t)
    (hi : (i:ℝ) ≤ 10000*M+1) :
    exp (-90000*M) ≤ ceiling μ M i t := by
  exact exp_le_exp.mpr (by linarith [mul_nonneg (gain_pos hμ).le ht])

theorem ceiling_derivative (μ M : ℝ) (i : ℕ) (t : ℝ) :
    HasDerivAt (ceiling μ M i) (gain μ * ceiling μ M i t) t := by
  have h := (((hasDerivAt_id' t).const_mul (gain μ)).const_add (2*M-9*i)).exp
  exact h.congr_deriv (by unfold ceiling; ring)

theorem ceiling_bound (hμ : 0 ≤ μ) (hM : 5 ≤ M) (hn : (n:ℝ) ≤ 10000*M+1)
    (h₀ : ∀ t ∈ Icc 0 S, E 0 t ≤ exp M)
    (hz : ∀ i < n, E (i+1) 0 ≤ 0)
    (hc : ∀ i < n, ContinuousOn (E (i+1)) (Icc 0 S))
    (hd : ∀ i < n, ∀ t ∈ Ioo 0 S, ∃ z,
      HasDerivAt (E (i+1)) z t ∧ z ≤ μ * E i t + exp (-90000*M)) :
    ∀ i ≤ n, ∀ t ∈ Icc 0 S, E i t ≤ ceiling μ M i t := by
  intro i
  induction i with
  | zero =>
    intro _ s hs
    apply (h₀ s hs).trans
    apply exp_le_exp.mpr
    simp only [Nat.cast_zero,mul_zero,sub_zero]
    linarith [mul_nonneg (gain_pos hμ).le hs.1]
  | succ i ih =>
    intro hi s hs
    have ha : AntitoneOn (E (i+1) - ceiling μ M (i+1)) (Icc 0 S) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
      · exact (hc i hi).sub fun t _ =>
          (ceiling_derivative μ M (i+1) t).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        obtain ⟨_,h,_⟩ := hd i hi t ht
        exact (h.sub (ceiling_derivative μ M (i+1) t)).differentiableAt.differentiableWithinAt

      intro t ht
      rw [interior_Icc] at ht
      obtain ⟨z,h,hz'⟩ := hd i hi t ht
      have hf := ceiling_floor hμ hM ht.1.le
        ((Nat.cast_le.mpr hi).trans hn)
      have he := ih (Nat.le_of_succ_le hi) t (Ioo_subset_Icc_self ht)
      rw [ceiling_succ] at he
      rw [(h.sub (ceiling_derivative μ M (i+1) t)).deriv]
      apply sub_nonpos.mpr
      apply hz'.trans
      exact (add_le_add (mul_le_mul_of_nonneg_left he hμ) hf).trans_eq (by
        unfold gain
        ring)
    have hh := ha (left_mem_Icc.mpr (hs.1.trans hs.2)) hs hs.1
    simp only [Pi.sub_apply] at hh
    exact sub_nonpos.mp (hh.trans (sub_nonpos.mpr
      ((hz i hi).trans (exp_pos _).le)))

theorem ladder (hμ : 0 ≤ μ) (hM : 5 ≤ M) (hn : 10000*M ≤ (n:ℝ))
    (hn' : (n:ℝ) ≤ 10000*M+1) (hS : gain μ * S ≤ M)
    (h₀ : ∀ t ∈ Icc 0 S, E 0 t ≤ exp M)
    (hz : ∀ i < n, E (i+1) 0 ≤ 0)
    (hc : ∀ i < n, ContinuousOn (E (i+1)) (Icc 0 S))
    (hd : ∀ i < n, ∀ t ∈ Ioo 0 S, ∃ z,
      HasDerivAt (E (i+1)) z t ∧ z ≤ μ * E i t + exp (-90000*M))
    (ht : t ∈ Icc 0 S) : E n t ≤ exp (-80000*M) := by
  exact (ceiling_bound hμ hM hn' h₀ hz hc hd n le_rfl _ ht).trans
    (exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left ht.2 (gain_pos hμ).le]))

end GsqgSingular.BareGlue
