/- The projection estimate adapts the real correction in HyperplaneBound,
   based on Jianuo Xu, x-jn/gsqg-blowup, Gsqg/Forced.lean, commit
   5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0.
   Here the constraint and the normal are both complex. -/
module

public import GsqgSingular.HyperplaneComplex
public import GsqgSingular.HyperplaneDerivative

@[expose] public section

/-!
# A complex normal without a reflection assumption

Multiplication by i is represented by a real orthogonal complex structure
I, independent of the Hamiltonian rotation J. The complex constraint is
two orthogonal real constraints of equal norm. Orthogonal projection
therefore gives exactly |z|/‖y‖, without a loss of √2.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open MeasureTheory Set Filter
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a t s N p : ℝ} {x y : E} {z : ℂ}
variable (J I : Rotation E)

def hBracket (y x : E) : ℂ := ⟨bracket J (I.op y) x,-bracket J y x⟩

def hNormal (y : E) (z : ℂ) := normal J (I.op y) z.re + normal J y (-z.im)

theorem hBracket_eq : hBracket J I y x = z ↔
    bracket J (I.op y) x = z.re ∧ bracket J y x = -z.im := by
  rw [Complex.ext_iff]
  exact and_congr_right fun _ => neg_eq_iff_eq_neg

theorem Rotation.ne_zero (I : Rotation E) (hy : y ≠ 0) : I.op y ≠ 0 :=
  norm_ne_zero_iff.mp ((I.norm y).trans_ne (norm_ne_zero_iff.mpr hy))

theorem hNormal_bracket (hy : y ≠ 0) (z : ℂ) :
    hBracket J I y (hNormal J I y z) = z := by
  have hz : ⟪I.op y,y⟫ = 0 := bracket_self I _
  have hz' : ⟪y,I.op y⟫ = 0 := by rw [real_inner_comm,hz]
  rw [hBracket_eq,hNormal]
  have h₁ := normal_bracket J (I.ne_zero hy) z.re
  have h₂ := normal_bracket J hy (-z.im)
  unfold bracket at h₁ h₂ ⊢
  rw [inner_add_right,inner_add_right,h₁,h₂]
  simp only [normal,real_inner_smul_right,J.inner,hz,hz',mul_zero,add_zero,zero_add,and_self]

theorem hNormal_norm (hy : y ≠ 0) (z : ℂ) : ‖hNormal J I y z‖ = ‖z‖ / ‖y‖ := by
  have ho : ⟪normal J (I.op y) z.re,normal J y (-z.im)⟫ = 0 := by
    rw [normal,normal,real_inner_smul_left,real_inner_smul_right,J.inner,
      show ⟪I.op y,y⟫ = 0 from bracket_self I _,mul_zero,mul_zero]
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [hNormal,norm_add_sq_real,ho,mul_zero,add_zero,normal_norm J (I.ne_zero hy),
    normal_norm J hy,I.norm,div_pow,div_pow,div_pow,sq_abs,sq_abs,neg_sq,
    Complex.sq_norm,Complex.normSq_apply,add_div]
  ring

theorem hNormal_orthogonal (hy : y ≠ 0) (hx : hBracket J I y x = z) :
    ⟪hNormal J I y z,x - hNormal J I y z⟫ = 0 := by
  have he := (hBracket_eq J I).mp hx
  have hn := (hBracket_eq J I).mp (hNormal_bracket J I hy z)
  let v := hNormal J I y z
  have h₁ : ⟪J.op (I.op y),x - v⟫ = 0 :=
    (inner_sub_right _ _ _).trans (sub_eq_zero.mpr (he.1.trans hn.1.symm))
  have h₂ : ⟪J.op y,x - v⟫ = 0 :=
    (inner_sub_right _ _ _).trans (sub_eq_zero.mpr (he.2.trans hn.2.symm))
  change ⟪normal J (I.op y) z.re + normal J y (-z.im),x - v⟫ = 0
  rw [inner_add_left,normal,normal,real_inner_smul_left,real_inner_smul_left,h₁,h₂]
  simp

theorem hNormal_pythagoras (hy : y ≠ 0) (hx : hBracket J I y x = z) :
    ‖x‖ ^ 2 = ‖hNormal J I y z‖ ^ 2 + ‖x - hNormal J I y z‖ ^ 2 := by
  have h := norm_add_sq_real (hNormal J I y z) (x - hNormal J I y z)
  rwa [add_sub_cancel,hNormal_orthogonal J I hy hx,mul_zero,add_zero] at h

theorem hNormal_min (hy : y ≠ 0) (hx : hBracket J I y x = z) :
    ‖hNormal J I y z‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (hNormal_pythagoras J I hy hx).symm

theorem hNormal_unique (hy : y ≠ 0) (hx : hBracket J I y x = z)
    (hm : ‖x‖ ≤ ‖hNormal J I y z‖) : x = hNormal J I y z := by
  have he := hm.antisymm (hNormal_min J I hy hx)
  have h := hNormal_pythagoras J I hy hx
  rw [he,eq_comm,add_eq_left] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (eq_zero_of_pow_eq_zero h))

theorem hBracket_bound (y x : E) : ‖hBracket J I y x‖ ≤ ‖y‖ * ‖x‖ := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [hBracket,bracket]
    rfl
  rw [mul_comm,← div_le_iff₀ (norm_pos_iff.mpr hy),← hNormal_norm J I hy]
  exact hNormal_min J I hy rfl

theorem hEnergy_lower {D : E →L[ℝ] E} (hD : ‖D‖ ≤ N) (hy : y ≠ 0)
    (hpos : ∀ w, hBracket J I y w = 0 → 0 ≤ energy D w) (x : E)
    (hp : ‖hBracket J I y x‖ / ‖y‖ ≤ p) :
    -(3 * N * ‖x‖ * p) ≤ energy D x := by
  let v := hNormal J I y (hBracket J I y x)
  have hv : ‖v‖ ≤ p := (hNormal_norm J I hy _).trans_le hp
  have hvx : ‖v‖ ≤ ‖x‖ := hNormal_min J I hy rfl
  have hN := (norm_nonneg _).trans hD
  have hp' := (norm_nonneg _).trans hv
  have he : hBracket J I y (x - v) = 0 := by
    have he' : hBracket J I y v = hBracket J I y x := hNormal_bracket J I hy _
    have hs : hBracket J I y x - hBracket J I y v = 0 := sub_eq_zero.mpr he'.symm
    rw [← hs]
    apply Complex.ext <;> simp [hBracket,bracket,inner_sub_right]
    ring
  have hl := hpos _ he
  unfold energy at hl ⊢
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right] at hl
  have hDv := (D.le_of_opNorm_le hD v).trans (mul_le_mul_of_nonneg_left hv hN)
  have hDx := D.le_of_opNorm_le hD x
  have h₁ := (abs_real_inner_le_norm x (D v)).trans
    (mul_le_mul_of_nonneg_left hDv (norm_nonneg _))
  have h₂ := (abs_real_inner_le_norm v (D x)).trans (mul_le_mul hv hDx (norm_nonneg _) hp')
  have h₃ := (real_inner_le_norm v (D v)).trans
    (mul_le_mul hvx hDv (norm_nonneg _) (norm_nonneg _))
  linarith only [hl,(abs_le.mp h₁).1,(abs_le.mp h₂).1,h₃]

end GsqgSingular.Hyperplane
