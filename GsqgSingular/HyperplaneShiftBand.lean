module

public import GsqgSingular.HyperplaneShift

@[expose] public section

/-!
# Uniform resolvent bounds across the collision of the two eigenlines

Work with the sum projection. On its range the square of the generator
is the squared growth rate. The centre only requires a coercive form.
No bound for an individual spectral projection enters the estimate.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {κ ζ m M C σ K : ℝ} {J : Rotation E} {H : E →L[ℝ] E} {g d : E}

def sumProject (J : Rotation E) (g d : E) := project J d g + project J g d

theorem sumProject_apply (J : Rotation E) (g d x : E) :
    sumProject J g d x = project J d g x + project J g d x := rfl

theorem centre_sum (J : Rotation E) (g d x : E) :
    centre J g d x = x - sumProject J g d x := by
  rw [centre,sumProject_apply,add_comm,sub_sub]

theorem shift_square (A : E →L[ℝ] E) {x : E} (hx : A (A x) = σ ^ 2 • x) :
    (ζ ^ 2 - σ ^ 2) • x = ζ • shift A ζ x + A (shift A ζ x) := by
  rw [shift_apply,map_sub,map_smul,hx,smul_sub,smul_smul,sub_smul,sq,sub_add_sub_cancel]

theorem shift_square_bound {A : E →L[ℝ] E} (hA : ‖A‖ ≤ K) (hσ : 2 * |σ| ≤ |ζ|)
    {x : E} (hx : A (A x) = σ ^ 2 • x) :
    ζ ^ 2 * ‖x‖ ≤ 2 * (|ζ| + K) * ‖shift A ζ x‖ := by
  have hδ : ζ ^ 2 ≤ 2 * (ζ ^ 2 - σ ^ 2) := by
    have h := pow_le_pow_left₀ (by positivity) hσ 2
    rw [mul_pow,sq_abs,sq_abs] at h
    linarith only [h,sq_nonneg σ]
  have h := norm_add_le (ζ • shift A ζ x) (A (shift A ζ x))
  rw [← shift_square A hx,norm_smul,Real.norm_eq_abs,norm_smul,Real.norm_eq_abs] at h
  linarith only [h,A.le_of_opNorm_le hA (shift A ζ x),
    mul_le_mul_of_nonneg_right (hδ.trans (mul_le_mul_of_nonneg_left (le_abs_self _)
      (by norm_num : (0:ℝ) ≤ 2))) (norm_nonneg x)]

namespace Eigenpair

variable (w : Eigenpair J κ H σ g d)
include w

theorem sumProject_comm (x : E) :
    sumProject J g d (generator J κ H x) = generator J κ H (sumProject J g d x) := by
  simp only [sumProject_apply,w.project_comm,w.swap.project_comm,map_add]

theorem sumProject_shift (ζ : ℝ) (x : E) :
    sumProject J g d (shift (generator J κ H) ζ x) =
      shift (generator J κ H) ζ (sumProject J g d x) := by
  rw [shift_apply,shift_apply,map_sub,map_smul,w.sumProject_comm]

theorem centre_shift (ζ : ℝ) (x : E) :
    centre J g d (shift (generator J κ H) ζ x) =
      shift (generator J κ H) ζ (centre J g d x) := by
  rw [centre_sum,centre_sum,map_sub,w.sumProject_shift]

theorem sumProject_square (x : E) :
    generator J κ H (generator J κ H (sumProject J g d x)) =
      σ ^ 2 • sumProject J g d x := by
  simp only [sumProject_apply,project_apply,map_add,map_smul,w.grow,w.decay,
    smul_add,smul_smul]
  congr 2 <;> ring

theorem centre_shift_bound (hm : 0 < m) (hH : ‖H‖ ≤ M)
    (hlo : ∀ y, bracket J d y = 0 → bracket J g y = 0 → m * ‖y‖ ^ 2 ≤ energy H y)
    (hsum : ∀ x, ‖sumProject J g d x‖ ≤ C * ‖x‖) (ζ : ℝ) (x : E) :
    (|ζ| + |κ|) * ‖centre J g d x‖ ≤
      (M + 1) / m * (1 + C) * ‖shift (generator J κ H) ζ x‖ := by
  have hg : bracket J g (centre J g d x) = 0 := by
    rw [centre_swap]
    exact w.swap.centre_orth x
  have h := shift_coercive J κ ζ hm hH _ (hlo _ (w.centre_orth x) hg)
  rw [← w.centre_shift] at h
  have hM := (norm_nonneg _).trans hH
  refine h.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [centre_sum,add_mul,one_mul]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (hsum _))

theorem band_shift_bound (hm : 0 < m) (hH : ‖H‖ ≤ M) (hκ : |κ| ≤ K)
    (hlo : ∀ y, bracket J d y = 0 → bracket J g y = 0 → m * ‖y‖ ^ 2 ≤ energy H y)
    (hC : 0 ≤ C) (hsum : ∀ x, ‖sumProject J g d x‖ ≤ C * ‖x‖)
    (hσ : 2 * |σ| ≤ |ζ|) (x : E) :
    ζ ^ 2 * ‖x‖ ≤ ((M+1) / m * (1+C) + 2 * (1 + K*M) * C) * (1+|ζ|) *
      ‖shift (generator J κ H) ζ x‖ := by
  let F := shift (generator J κ H) ζ x
  let B := (M+1) / m * (1+C)
  have hM := (norm_nonneg _).trans hH
  have hK := (abs_nonneg _).trans hκ
  have hB : 0 ≤ B := by unfold B; positivity
  have hc : ζ ^ 2 * ‖centre J g d x‖ ≤ B * (1+|ζ|) * ‖F‖ := by
    have hl : |ζ| * ‖centre J g d x‖ ≤ B * ‖F‖ :=
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg κ))
        (norm_nonneg _)).trans (w.centre_shift_bound hm hH hlo hsum ζ x)
    rw [← sq_abs,sq,mul_assoc]
    refine (mul_le_mul_of_nonneg_left hl (abs_nonneg _)).trans ?_
    linarith only [mul_nonneg hB (norm_nonneg F)]
  have hp : ζ ^ 2 * ‖sumProject J g d x‖ ≤ 2 * (1+K*M) * C * (1+|ζ|) * ‖F‖ := by
    have hA := (generator_norm J κ H).trans (mul_le_mul hκ hH (norm_nonneg _) hK)
    have hu := shift_square_bound hA hσ (w.sumProject_square x)
    rw [← w.sumProject_shift] at hu
    refine hu.trans ?_
    have hv : |ζ| + K*M ≤ (1+K*M)*(1+|ζ|) := by
      linarith only [mul_nonneg (mul_nonneg hK hM) (abs_nonneg ζ)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hv zero_le_two) (hsum F) (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hx : ‖x‖ ≤ ‖centre J g d x‖ + ‖sumProject J g d x‖ := by
    rw [centre_sum]
    exact norm_le_norm_sub_add _ _
  rw [add_mul,add_mul]
  exact (mul_le_mul_of_nonneg_left hx (sq_nonneg ζ)).trans (by rw [mul_add]; exact add_le_add hc hp)

end Eigenpair
end GsqgSingular.Hyperplane
