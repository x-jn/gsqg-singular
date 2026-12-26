/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphJet
public import GsqgSingular.SlowGraphBracket

@[expose] public section

/-!
# The two shear rows in the moving-graph equation

The first row is β y and the second is β / 2. Both have precisely one
horizontal coefficient, at frequency zero.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 720000
open Set
open scoped ENNReal
namespace GsqgSingular.SlowGraph.Clock
open Causal Horizontal Horizontal.Capped Horizontal.VerticalJet

variable {T ε : ℝ} {G : Grid} {m : ℕ} (C : Clock T)

theorem domain_abs (he : ε ≤ 1/10) {y : ℝ} (hy : y ∈ domain ε) : |y| ≤ 2 := by
  rcases hy with hy|hy <;> exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩

def shearValue (i j : ℕ) (y : ℝ) : ℂ :=
  if i = 0 then (if j = 0 then ↑y else if j = 1 then 1 else 0)
  else if i = 1 ∧ j = 0 then 1/2 else 0

theorem shearValue_bound (i j : ℕ) {y : ℝ} (hy : |y| ≤ 2) : ‖shearValue i j y‖ ≤ 2 := by
  unfold shearValue
  split_ifs <;> norm_num [Real.norm_eq_abs, norm_div]
  exact hy

theorem shearValue_derivative (i j : ℕ) (y : ℝ) :
    HasDerivAt (shearValue i j) (shearValue i (j+1) y) y := by
  unfold shearValue
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · simpa [hi,hj] using (hasDerivAt_id' y).ofReal_comp
    · simpa [hi,hj] using
        (hasDerivAt_const y (if j = 1 then (1:ℂ) else 0))
  · simpa [hi] using
      (hasDerivAt_const y (if i = 1 ∧ j = 0 then (1/2:ℂ) else 0))

def shearLabel (i : ℕ) : Vertical (Time T) where
  read j _ := shearValue i j
  continuous j := by
    unfold shearValue
    split_ifs <;> fun_prop
  differentiates j _ y := shearValue_derivative i j y

def shearSignal (β : Scalar T) (i : ℕ) : Vertical (Time T) :=
  (shearLabel i).scaled (complexify β)

def shear (G : Grid) (ε : ℝ) (m : ℕ) (β : Scalar T) (i : ℕ) :
    C.Paths G (domain ε) m :=
  place G ∞ C.weights 0 ((shearSignal β i).path (domain ε) m)

theorem shear_eval (G : Grid) (m : ℕ) (β : Scalar T) (i : ℕ)
    (x : ℝ) (t : Time T) (y : domain ε) :
    evaluation G C.weights m x t y (C.shear G ε m β i) =
      ↑(β t) * shearValue i 0 y := by
  rw [evaluation,ContinuousLinearMap.comp_apply,shear,synth_place]
  simp only [phase, Grid.freq_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_smul]
  rfl


theorem shear_bound (G : Grid) (he : ε ≤ 1/10) (m : ℕ) (β : Scalar T) (i : ℕ) :
    ‖C.shear G ε m β i‖ ≤ (m+1:ℝ) * (‖β‖*2) := by
  rw [shear,norm_place,Grid.freq_zero,uncapped_weight]
  refine C.weights.envelope_le _ _ (by positivity) fun t => ?_
  rw [factor_eq, abs_zero, mul_zero, Real.exp_zero, one_mul, A_zero_freq]
  refine (shearSignal β i).path_bound _ _ (by positivity) fun j _ y hy => ?_
  change ‖(β t : ℂ) * shearValue i j y‖ ≤ _
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul (β.norm_coe_le_norm t) (shearValue_bound _ _ (domain_abs he hy))
    (norm_nonneg _) (norm_nonneg _)

theorem shear_sum (G : Grid) (m N : ℕ) (β : Scalar T) (x : ℝ) (t : Time T)
    (y : domain ε) (z : ℝ) :
    (∑ i ∈ Finset.range (N+2),
      evaluation G C.weights m x t y (C.shear G ε m β i) * (z : ℂ)^(i+1)) =
      ((β t / 2 * ((y.val + z)^2-y.val^2) : ℝ) : ℂ) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp [shear_eval, shearValue]
  ring

end GsqgSingular.SlowGraph.Clock
