/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Real Hilbert space lemmas for the strip

A uniform lower bound after one square is added makes the original
noncoercive problem accessible by one Lax–Milgram inversion. This
avoids a compactness premise for the singular kernel.
-/

noncomputable section
open scoped InnerProductSpace
namespace GsqgSingular.Band.Hilbert

abbrev Bilin (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Symm (A : Bilin E) : Prop := ∀ x y, A x y = A y x

def Poly (Q : E → ℝ) : Prop := ∀ (x y : E) (t : ℝ),
  Q (x + t • y) = Q x + t * (Q (x+y) - Q x - Q y) + t ^ 2 * Q y

def polar (Q : E → ℝ) (x y : E) : ℝ := (Q (x+y) - Q x - Q y) / 2

variable {Q : E → ℝ}

omit [InnerProductSpace ℝ E] in
theorem polar_symm (Q : E → ℝ) (x y : E) : polar Q x y = polar Q y x := by
  unfold polar
  rw [add_comm x]
  ring

theorem Poly.zero (h : Poly Q) : Q 0 = 0 := by
  have hx := h 0 0 2
  rw [smul_zero, zero_add] at hx
  linarith

theorem Poly.smul (h : Poly Q) (x : E) (t : ℝ) : Q (t • x) = t ^ 2 * Q x := by
  simpa only [zero_add, h.zero, sub_zero, sub_self, mul_zero] using h 0 x t

theorem Poly.parallelogram (h : Poly Q) (x y : E) :
    Q (x+y) + Q (x-y) = 2 * (Q x + Q y) := by
  have hx := h x y (-1)
  rw [neg_one_smul, ← sub_eq_add_neg] at hx
  linarith

theorem Poly.polar_self (h : Poly Q) (x : E) : polar Q x x = Q x := by
  unfold polar
  have hx := h.parallelogram x x
  rw [sub_self, h.zero] at hx
  linarith

theorem Poly.polar_smul (h : Poly Q) (x y : E) (t : ℝ) :
    polar Q x (t • y) = t * polar Q x y := by
  unfold polar
  rw [h x y t, h.smul]
  ring

private theorem Poly.polar_double (h : Poly Q) (x y z : E) :
    polar Q x (y+z) + polar Q x (y-z) = 2 * polar Q x y := by
  unfold polar
  rw [← add_assoc, ← add_sub_assoc]
  linarith only [h.parallelogram (x+y) z, h.parallelogram y z]

theorem Poly.polar_add (h : Poly Q) (x y z : E) :
    polar Q x (y+z) = polar Q x y + polar Q x z := by
  have hx := h.polar_double x z y
  rw [add_comm z, ← neg_sub y z, ← neg_one_smul ℝ (y-z), h.polar_smul] at hx
  linarith only [hx, h.polar_double x y z]

private theorem Poly.polar_bd_aux (h : Poly Q) {C : ℝ} (hb : ∀ x, |Q x| ≤ C * ‖x‖ ^ 2)
    (x y : E) : |polar Q x y| ≤ C * (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 := by
  have h₁ := abs_le.mp (hb (x+y))
  have h₂ := abs_le.mp (hb (x-y))
  have hp := congrArg (fun t => C * t) (parallelogram_law_with_norm ℝ x y)
  unfold polar
  rw [abs_le]
  constructor <;> linarith only [h₁, h₂, hp, h.parallelogram x y]

theorem Poly.polar_bound (h : Poly Q) {C : ℝ} (hb : ∀ x, |Q x| ≤ C * ‖x‖ ^ 2)
    (x y : E) : ‖polar Q x y‖ ≤ C * ‖x‖ * ‖y‖ := by
  by_cases hx : x = 0
  · simp [polar, hx, h.zero]
  by_cases hy : y = 0
  · simp [polar, hy, h.zero]
  have h₁ := h.polar_bd_aux hb (‖y‖ • x) (‖x‖ • y)
  rw [h.polar_smul, polar_symm, h.polar_smul, polar_symm, abs_mul, abs_mul,
    abs_norm, abs_norm, norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg y),
    Real.norm_of_nonneg (norm_nonneg x)] at h₁
  rw [Real.norm_eq_abs]
  apply le_of_mul_le_mul_left _ (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy))
  linarith only [h₁]

theorem Poly.represent (h : Poly Q) {C : ℝ} (hb : ∀ x, |Q x| ≤ C * ‖x‖ ^ 2) :
    ∃ A : Bilin E, Symm A ∧ ∀ x, A x x = Q x := by
  let b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (polar Q)
    (fun x y z => by rw [polar_symm, h.polar_add, polar_symm Q z x, polar_symm Q z y])
    (fun t x y => by rw [polar_symm, h.polar_smul, polar_symm, smul_eq_mul])
    h.polar_add (fun t x y => h.polar_smul x y t)
  exact ⟨b.mkContinuous₂ C (h.polar_bound hb), polar_symm Q, h.polar_self⟩

def J : Bilin E := innerSL ℝ

theorem J_apply (x y : E) : J x y = ⟪x,y⟫_ℝ := rfl
theorem J_self (x : E) : J x x = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq _
theorem J_symm : Symm (J : Bilin E) := fun x y => real_inner_comm y x

def rank (e : E) : Bilin E := (innerSL ℝ e).smulRight (innerSL ℝ e)

theorem rank_apply (e x y : E) : rank e x y = ⟪e,x⟫_ℝ * ⟪e,y⟫_ℝ := rfl

theorem rank_self (e x : E) : rank e x x = ⟪e,x⟫_ℝ ^ 2 := (sq _).symm

theorem sub_left (A : Bilin E) (x y z : E) : A (x-y) z = A x z - A y z := by
  rw [map_sub, sub_apply]

theorem smul_left (A : Bilin E) (x y : E) (t : ℝ) : A (t • x) y = t * A x y := by
  rw [map_smul, smul_apply, smul_eq_mul]

theorem smul_right (A : Bilin E) (x y : E) (t : ℝ) : A x (t • y) = t * A x y := by
  rw [map_smul, smul_eq_mul]

theorem sub_sq (A : Bilin E) (ha : Symm A) (x y : E) (t : ℝ) :
    A (x - t • y) (x - t • y) = A x x - 2 * t * A y x + t ^ 2 * A y y := by
  rw [sub_left, smul_left, map_sub, map_sub, smul_right, smul_right, ha x y]
  ring

variable [CompleteSpace E]

/-- If a nonnegative form has bottom zero and is coercive after
adding one square, zero is attained in exactly one direction. -/
theorem rank_one_minimum {A : Bilin E} {e : E} {g γ : ℝ}
    (hs : Symm A) (hn : ∀ x, 0 ≤ A x x)
    (ht : ∀ c : ℝ, (∀ x, c * ‖x‖ ^ 2 ≤ A x x) → c ≤ 0)
    (hg : 0 < g) (hγ : 0 < γ)
    (hgap : ∀ x, γ * ‖x‖ ^ 2 ≤ A x x + g * ⟪e,x⟫_ℝ ^ 2) :
    ∃ v : E, ⟪e,v⟫_ℝ = 1 ∧ (∀ y, A v y = 0) ∧
      ∀ x, A x x = 0 ↔ x = ⟪e,x⟫_ℝ • v := by
  let C := A + g • rank e
  have hC (x y : E) : C x y = A x y + g * (⟪e,x⟫_ℝ * ⟪e,y⟫_ℝ) := rfl
  have hcs : Symm C := fun x y => by rw [hC, hC, hs x y, mul_comm ⟪e,x⟫_ℝ]
  have hc : IsCoercive C := by
    refine ⟨γ, hγ, fun x => ?_⟩
    rw [hC, mul_assoc, ← sq, ← sq]
    exact hgap x
  let u := hc.continuousLinearEquivOfBilin.symm e
  have hu (x : E) : C u x = ⟪e,x⟫_ℝ := by
    rw [← hc.continuousLinearEquivOfBilin_apply]
    simp [u]
  let b := 1 - g * ⟪e,u⟫_ℝ
  have hu' (x : E) : A u x = b * ⟪e,x⟫_ℝ := by
    have he := hu x
    rw [hC] at he
    unfold b
    linarith
  have hb : 0 ≤ b := by
    by_contra! h
    have hp : 0 < ⟪e,u⟫_ℝ := lt_of_not_ge fun he =>
      h.not_ge (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hg.le he).trans zero_le_one))
    exact (mul_neg_of_neg_of_pos h hp).not_ge ((hn u).trans_eq (hu' u))
  have hx (x : E) : g * b * ⟪e,x⟫_ℝ ^ 2 ≤ A x x := by
    have hp : 0 ≤ C (x - (g * ⟪e,x⟫_ℝ) • u) (x - (g * ⟪e,x⟫_ℝ) • u) :=
      le_trans (mul_nonneg hγ.le (sq_nonneg _)) (by
        rw [hC, ← sq]
        exact hgap _)
    rw [sub_sq C hcs, hu, hu, hC] at hp
    unfold b
    linarith only [hp]
  have hb0 : b = 0 := by
    apply le_antisymm _ hb
    by_contra! h
    have h' := ht (b * γ / (1+b)) (fun x => by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 1+b)]
      linarith only [mul_le_mul_of_nonneg_left (hgap x) hb, hx x])
    exact (show 0 < b * γ / (1+b) by positivity).not_ge h'
  let v := g • u
  have he : ⟪e,v⟫_ℝ = 1 := by
    unfold v
    rw [real_inner_smul_right]
    exact (sub_eq_zero.mp hb0).symm
  have hv (y : E) : A v y = 0 := by rw [show v = g • u from rfl, smul_left, hu', hb0]; ring
  refine ⟨v, he, hv, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h' := hgap (x - ⟪e,x⟫_ℝ • v)
    rw [sub_sq A hs, h, hv, hv, inner_sub_right, real_inner_smul_right, he] at h'
    have hz : ‖x - ⟪e,x⟫_ℝ • v‖ ^ 2 ≤ 0 := by
      apply le_of_mul_le_mul_left _ hγ
      linarith only [h']
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x - ⟪e,x⟫_ℝ • v)]))
  · rw [h, smul_left, hv, mul_zero]

end GsqgSingular.Band.Hilbert
