module

public import GsqgSingular.HyperplaneProjection
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

@[expose] public section

/-!
# Inverting a real shift of a Hamiltonian generator

On a coercive vector, pairing the equation with Hx controls the spectral
parameter and pairing with Jx controls the frequency. To obtain existence
from estimates, the range is closed by the lower bound. Its orthogonal
complement is killed by the corresponding bound at the opposite shift.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open scoped RealInnerProductSpace NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {κ ζ m M C σ : ℝ} {J : Rotation E} {H : E →L[ℝ] E}

def shift (A : E →L[ℝ] E) (ζ : ℝ) := ζ • ContinuousLinearMap.id ℝ E - A

theorem shift_apply (A : E →L[ℝ] E) (ζ : ℝ) (x : E) :
    shift A ζ x = ζ • x - A x := rfl

theorem shift_frequency (J : Rotation E) (H : E →L[ℝ] E) (κ ζ : ℝ)
    (x : E) (hl : m * ‖x‖ ^ 2 ≤ energy H x) :
    |κ| * m * ‖x‖ ≤ ‖shift (generator J κ H) ζ x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have he : bracket J x (shift (generator J κ H) ζ x) = -κ * energy H x := by
    rw [shift_apply,generator_apply,bracket,inner_sub_right,real_inner_smul_right,
      real_inner_smul_right,J.inner,show ⟪J.op x,x⟫ = 0 from bracket_self J _,
      mul_zero,zero_sub,neg_mul,energy]
  have h := abs_bracket_le J x (shift (generator J κ H) ζ x)
  rw [he,abs_mul,abs_neg] at h
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hx)
  refine le_trans ?_ h
  linarith only [mul_le_mul_of_nonneg_left (hl.trans (le_abs_self _)) (abs_nonneg κ)]

theorem shift_parameter (J : Rotation E) (κ ζ : ℝ) (hH : ‖H‖ ≤ M)
    (x : E) (hl : m * ‖x‖ ^ 2 ≤ energy H x) :
    |ζ| * m * ‖x‖ ≤ M * ‖shift (generator J κ H) ζ x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have he : ⟪H x,shift (generator J κ H) ζ x⟫ = ζ * energy H x := by
    rw [shift_apply,inner_sub_right,energy_cancel,sub_zero,real_inner_smul_right,
      real_inner_comm,energy]
  have h := (abs_real_inner_le_norm (H x) (shift (generator J κ H) ζ x)).trans
    (mul_le_mul_of_nonneg_right (H.le_of_opNorm_le hH x) (norm_nonneg _))
  rw [he,abs_mul] at h
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hx)
  linarith only [h,mul_le_mul_of_nonneg_left (hl.trans (le_abs_self _)) (abs_nonneg ζ)]

theorem shift_coercive (J : Rotation E) (κ ζ : ℝ) (hm : 0 < m)
    (hH : ‖H‖ ≤ M) (x : E) (hl : m * ‖x‖ ^ 2 ≤ energy H x) :
    (|ζ| + |κ|) * ‖x‖ ≤ (M+1) / m * ‖shift (generator J κ H) ζ x‖ := by
  rw [div_mul_eq_mul_div,le_div_iff₀ hm]
  linarith only [shift_parameter J κ ζ hH x hl,shift_frequency J H κ ζ x hl]

theorem shift_dual (J : Rotation E) (κ ζ : ℝ) (hH : Symmetric H) (x y : E) :
    ⟪shift (generator J κ H) ζ x,J.op y⟫ =
      -⟪J.op (shift (generator J κ H) (-ζ) y),x⟫ := by
  rw [real_inner_comm,shift_apply,shift_apply,inner_sub_right,real_inner_smul_right,
    map_sub,map_smul,inner_sub_left,real_inner_smul_left]
  have h := bracket_cancel J hH κ y x
  unfold bracket at h
  linarith only [h]

theorem shift_injective {A : E →L[ℝ] E} (h : ∀ x, ‖x‖ ≤ C * ‖shift A ζ x‖) :
    Function.Injective (shift A ζ) := by
  intro x y he
  have hn := h (x-y)
  rw [map_sub,he,sub_self,norm_zero,mul_zero] at hn
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hn)

variable [CompleteSpace E]

/-- The surjectivity argument uses a real orthogonal complement, with
no compactness or finite-dimensionality assumption. -/
theorem shift_bijective (hH : Symmetric H) (hC : 0 ≤ C)
    (h₁ : ∀ x, ‖x‖ ≤ C * ‖shift (generator J κ H) ζ x‖)
    (h₂ : ∀ x, ‖x‖ ≤ C * ‖shift (generator J κ H) (-ζ) x‖) :
    Function.Bijective (shift (generator J κ H) ζ) := by
  let A := generator J κ H
  let T := shift A ζ
  have hT : AntilipschitzWith (⟨C,hC⟩ : ℝ≥0) T := T.antilipschitz_of_bound h₁
  have hc : IsClosed (T.range : Set E) := hT.isClosed_range T.uniformContinuous
  have := hc.completeSpace_coe
  refine ⟨hT.injective,?_⟩
  change Function.Surjective T.toLinearMap
  rw [← LinearMap.range_eq_top,← T.range.orthogonal_orthogonal,Submodule.eq_top_iff']
  intro x w hw
  let y := -J.op w
  have hy : J.op y = w := by rw [show y = -J.op w from rfl,map_neg,J.sq,neg_neg]
  have hz : shift A (-ζ) y = 0 := by
    let u := J.op (shift A (-ζ) y)
    have hh : ⟪T u,J.op y⟫ = 0 := hy.symm ▸ (show ⟪T u,w⟫ = 0 from hw _ ⟨u,rfl⟩)
    have he : ⟪T u,J.op y⟫ = -⟪u,u⟫ := shift_dual J κ ζ hH u y
    rw [he,neg_eq_zero,real_inner_self_eq_norm_sq] at hh
    have hu : ‖u‖ = 0 := eq_zero_of_pow_eq_zero hh
    rw [show u = J.op (shift A (-ζ) y) from rfl,J.norm] at hu
    exact norm_eq_zero.mp hu
  have hy' : y = 0 := shift_injective h₂ (hz.trans (map_zero _).symm)
  rw [← hy,hy',map_zero,inner_zero_left]

theorem shift_inverse (hH : Symmetric H) (hC : 0 ≤ C)
    (h₁ : ∀ x, ‖x‖ ≤ C * ‖shift (generator J κ H) ζ x‖)
    (h₂ : ∀ x, ‖x‖ ≤ C * ‖shift (generator J κ H) (-ζ) x‖) (F : E) :
    ∃ X, ζ • X - generator J κ H X = F ∧ ‖X‖ ≤ C * ‖F‖ ∧
      ∀ Y, ζ • Y - generator J κ H Y = F → Y = X := by
  have h := shift_bijective hH hC h₁ h₂
  obtain ⟨X,hX⟩ := h.2 F
  exact ⟨X,hX,(h₁ X).trans_eq (by rw [hX]),fun _ hY => h.1 (hY.trans hX.symm)⟩

end GsqgSingular.Hyperplane
