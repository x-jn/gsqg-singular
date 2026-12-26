/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RateReindex
public import GsqgSingular.TriadBound

@[expose] public section

/-!
# Periodic tame energy bound with the singular Wiener control

The three slots of the pointwise majorant yield six separable sums.
Each has sum exactly the product of the scalar control and the energy.
The estimate applies unchanged to finitely supported and rapidly decreasing
conjugate-symmetric coefficient sequences.
-/

noncomputable section
namespace GsqgSingular.Galerkin
namespace Rate

theorem summable_hs (m : ℕ) {a : Coeff} (ha : Synthesis.Moments a) :
    Summable (fun k => hsWeight m k * ‖a k‖ ^ 2) := by
  let B := ∑' k, ‖a k‖
  have hb (k) : ‖a k‖ ≤ B := ha.summable.le_tsum k (fun _ _ => norm_nonneg _)
  refine ((ha (2 * m)).mul_right B).of_nonneg_of_le
    (fun k => mul_nonneg (Triad.weight_nonneg _ _) (sq_nonneg _)) ?_
  intro k
  rw [sq, ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (weight_le _ _) (norm_nonneg _))
    (hb k) (norm_nonneg _) (mul_nonneg (pow_nonneg (Decay.weight_pos k).le _) (norm_nonneg _))

theorem summable_control {α : ℝ} (hα : 1 < α) (hu : α ≤ 2)
    {a : Coeff} (ha : Synthesis.Moments a) :
    Summable (fun k => freq k ^ α * ‖a k‖) := by
  refine (ha 2).of_nonneg_of_le
    (fun k => mul_nonneg (Real.rpow_nonneg (freq_nonneg _) _) (norm_nonneg _)) ?_
  intro k
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [← Real.rpow_two]
  exact (Real.rpow_le_rpow (freq_nonneg _) (freq_le _) (zero_lt_one.trans hα).le).trans
    (Real.rpow_le_rpow_of_exponent_le (Decay.one_le_weight k) hu)

/-- This identity is independent of the exponent and of the choice of weight. -/
theorem separated {b c : Mode → ℝ} {B C : ℝ}
    (hb : HasSum b B) (hc : HasSum c C) (hb₀ : 0 ≤ b) (hc₀ : 0 ≤ c) (m : ℕ) :
    HasSum (fun x : Mode × Mode =>
      let p := x.1
      let q := x.2
      let r := third p q
      (4^m / 2) * (b p * (c q + c r) + b q * (c r + c p) + b r * (c p + c q)))
        (3 * (4^m * B * C)) := by
  have hs := hb.mul hc (hb.summable.mul_of_nonneg hc.summable hb₀ hc₀)
  have h := (permute (F := fun p q _ => b p * c q) hs).mul_left ((4:ℝ)^m / 2)
  rw [show (4:ℝ)^m / 2 * (6 * (B * C)) = 3 * (4^m * B * C) by ring] at h
  exact h.congr_fun fun x => by dsimp only; ring

end Rate

/-- Tame estimate on the full energy derivative, with a constant independent
of frequency support and of the exponent in the singular interval. -/
theorem abs_energyRate_le {α : ℝ} (hα : 1 < α) (hu : α ≤ 2) (m : ℕ)
    {a : Coeff} (ha : Synthesis.Moments a) (hs : Synthesis.Symmetric a) :
    |energyRate α m a| ≤ 4^m * control α a * hsEnergy m a := by
  have hb : HasSum (fun k => freq k ^ α * ‖a k‖) (control α a) :=
    (Rate.summable_control hα hu ha).hasSum
  have hc : HasSum (fun k => hsWeight m k * ‖a k‖ ^ 2) (hsEnergy m a) :=
    (Rate.summable_hs m ha).hasSum
  have H := Rate.separated hb hc
    (fun k => mul_nonneg (Real.rpow_nonneg (freq_nonneg _) _) (norm_nonneg _))
    (fun k => mul_nonneg (Triad.weight_nonneg m k) (sq_nonneg _)) m
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 3)
  rw [← abs_of_pos (by norm_num : (0:ℝ) < 3), ← abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3),
    ← Real.norm_eq_abs]
  refine (Rate.hasSum_cycle hu m ha hs).norm_le_of_bounded H ?_
  rintro ⟨p,q⟩
  simp only [Real.norm_eq_abs, abs_mul]
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)).trans ?_
  rw [norm_mul, norm_mul, ← mul_assoc, ← mul_assoc]
  exact cycle_bound_product hα hu m a (Rate.resonance p q)

/-- Form with the common upper constant used in the Galerkin and continuation arguments. -/
theorem energyRate_le {α : ℝ} (hα : 1 < α) (hu : α ≤ 2) (m : ℕ)
    {a : Coeff} (ha : Synthesis.Moments a) (hs : Synthesis.Symmetric a) :
    energyRate α m a ≤ (2 * 4^m) * control α a * hsEnergy m a := by
  have H := abs_energyRate_le hα hu m ha hs
  linarith only [H, le_abs_self (energyRate α m a), abs_nonneg (energyRate α m a)]

end GsqgSingular.Galerkin

