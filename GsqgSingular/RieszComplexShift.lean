/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszOperators
public import GsqgSingular.HyperplaneGraphProjection

@[expose] public section

/-!
# Off-axis shifts of a positive Hamiltonian block

The vertical functions are realified as two copies of the real graph.
Testing by the energy operator kills both skew terms, including the
imaginary part of the shift. The coercive form gives surjectivity.
-/

noncomputable section
open Set MeasureTheory
open scoped RealInnerProductSpace
namespace GsqgSingular.Riesz
open Hyperplane (Pair Symmetric Rotation unitI generator energy)
open Band.Hilbert (Bilin)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {H B : E →L[ℝ] E} {s c : ℝ}

def doubledShift (P : E →L[ℝ] E) (z : ℂ) : Pair E →L[ℝ] Pair E :=
  z.re • ContinuousLinearMap.id ℝ _ + z.im • (unitI E).op - Hyperplane.block P P

theorem doubledShift_apply (P : E →L[ℝ] E) (z : ℂ) (X : Pair E) :
    doubledShift P z X = z.re • X + z.im • (unitI E).op X - Hyperplane.block P P X := rfl

theorem energy_shift (h : Symmetric H) (J : Rotation E) (k : ℝ) (z : ℂ) (X : Pair E) :
    ⟪Hyperplane.block H H X,doubledShift (generator J k H) z X⟫ =
      z.re * energy (Hyperplane.block H H) X := by
  have h₁ : ⟪Hyperplane.block H H X,(unitI E).op X⟫ = 0 := by
    rw [Hyperplane.unitI_apply]
    change ⟪H X.fst,-X.snd⟫ + ⟪H X.snd,X.fst⟫ = 0
    rw [inner_neg_right,h X.fst,real_inner_comm X.fst,neg_add_cancel]
  have h₂ : ⟪Hyperplane.block H H X,
      Hyperplane.block (generator J k H) (generator J k H) X⟫ = 0 := by
    change ⟪H X.fst,generator J k H X.fst⟫ + ⟪H X.snd,generator J k H X.snd⟫ = 0
    rw [Hyperplane.energy_cancel,Hyperplane.energy_cancel,add_zero]
  rw [doubledShift_apply,inner_sub_right,h₂,sub_zero,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,h₁,mul_zero,add_zero,energy,real_inner_comm X]

theorem double_positive (hl : ∀ x, c * ‖x‖^2 ≤ energy H x) (X : Pair E) :
    c * ‖X‖^2 ≤ energy (Hyperplane.block H H) X := by
  rw [WithLp.prod_norm_sq_eq_of_L2,mul_add,Hyperplane.block_energy]
  exact add_le_add (hl X.fst) (hl X.snd)

theorem shift_zero (hc : 0 < c) (hle : ∀ x, c*‖x‖^2 ≤ s * ⟪H x,B x⟫)
    {x : E} (h : H x = 0 ∨ B x = 0) : x = 0 := by
  by_contra hx
  have hh := (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hx))).trans_le (hle x)
  rcases h with h|h <;> simp [h] at hh

variable [CompleteSpace E]

theorem energy_bijective (hs : s ≠ 0) (hH : Symmetric H) (hc : 0 < c)
    (hle : ∀ x, c*‖x‖^2 ≤ s * ⟪H x,B x⟫) : Function.Bijective B := by
  let A : Bilin E := (innerSL ℝ).comp (s • (H.comp B))
  have he (x y : E) : A x y = s * ⟪H y,B x⟫ := by
    change ⟪s • H (B x),y⟫ = _
    rw [real_inner_smul_left,real_inner_comm,hH]
  have ha := op_coercive (A:=A) hc (fun x => (hle x).trans_eq (he x x).symm)
  constructor
  · intro x y hh
    exact sub_eq_zero.mp (shift_zero hc hle (Or.inr (by rw [map_sub,hh,sub_self])))
  intro y
  obtain ⟨x,hx⟩ := op_surjective ha (s • H y)
  have he' : s • H (B x) = s • H y := by
    rw [← hx]
    exact ext_inner_right ℝ fun t => (op_inner A x t).symm
  have hh : H (B x-y) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact smul_right_injective _ hs he'
  exact ⟨x,sub_eq_zero.mp (shift_zero hc hle (Or.inl hh))⟩

theorem positive_shift (h : Symmetric H) (J : Rotation E) (k : ℝ)
    (hc : 0 < c) (hl : ∀ x, c*‖x‖^2 ≤ energy H x) (z : ℂ) (hz : z.re ≠ 0) :
    Function.Bijective (doubledShift (generator J k H) z) := by
  apply energy_bijective hz (Hyperplane.block_symmetric h h) (mul_pos (sq_pos_of_ne_zero hz) hc)
  intro X
  rw [energy_shift h]
  linarith only [mul_le_mul_of_nonneg_left (double_positive hl X) (sq_nonneg z.re)]

end GsqgSingular.Riesz
