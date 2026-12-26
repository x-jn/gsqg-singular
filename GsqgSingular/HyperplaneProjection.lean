module

public import GsqgSingular.HyperplaneFrozen

@[expose] public section

/-!
# The two real eigenlines of the frozen Hamiltonian

Rank-one projectors are normalized by the symplectic pairing. The
complementary subspace is invariant. Its forward bound uses only
coercivity on that subspace and the already proved energy inequality.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open MeasureTheory Set GsqgSingular.Propagator
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a t r s κ σ m M : ℝ} {H : E →L[ℝ] E} {J : Rotation E} {g d x : E}

theorem bracket_swap (J : Rotation E) (x y : E) : bracket J x y = -bracket J y x := by
  rw [bracket, bracket, J.skew, real_inner_comm]

theorem bracket_smul_left (J : Rotation E) (c : ℝ) (x y : E) :
    bracket J (c • x) y = c * bracket J x y := by
  rw [bracket, bracket, map_smul, real_inner_smul_left]

theorem bracket_smul_right (J : Rotation E) (c : ℝ) (x y : E) :
    bracket J x (c • y) = c * bracket J x y := real_inner_smul_right _ _ _

def project (J : Rotation E) (g d : E) : E →L[ℝ] E :=
  ((bracket J d g)⁻¹ • innerSL ℝ (J.op d)).smulRight g

theorem project_apply (J : Rotation E) (g d x : E) :
    project J g d x = (bracket J d x / bracket J d g) • g := by
  rw [div_eq_mul_inv, mul_comm]
  rfl

theorem project_bracket (hp : bracket J d g ≠ 0) (x : E) :
    bracket J d (project J g d x) = bracket J d x := by
  rw [project_apply, bracket_smul_right, div_mul_cancel₀ _ hp]

theorem project_zero (hp : bracket J d g ≠ 0) :
    project J g d x = 0 ↔ bracket J d x = 0 := by
  constructor
  · intro hx
    rw [← project_bracket hp x, hx, bracket, inner_zero_right]
  · intro hx
    rw [project_apply, hx, zero_div, zero_smul]

theorem project_idem (hp : bracket J d g ≠ 0) (x : E) :
    project J g d (project J g d x) = project J g d x := by
  rw [project_apply, project_bracket hp, ← project_apply]

/-- The two spectral directions, with no normalization imposed on either. -/
structure Eigenpair (J : Rotation E) (κ : ℝ) (H : E →L[ℝ] E) (σ : ℝ) (g d : E) : Prop where
  symm : Symmetric H
  pair : bracket J d g ≠ 0
  grow : generator J κ H g = σ • g
  decay : generator J κ H d = (-σ) • d

def centre (J : Rotation E) (g d x : E) := x - project J g d x - project J d g x

theorem centre_swap (J : Rotation E) (g d x : E) :
    centre J g d x = centre J d g x := sub_right_comm _ _ _

namespace Eigenpair

variable (w : Eigenpair J κ H σ g d)
include w

theorem swap : Eigenpair J κ H (-σ) d g :=
  ⟨w.symm, by rw [bracket_swap]; exact neg_ne_zero.mpr w.pair, w.decay,
    by rw [neg_neg, w.grow]⟩

theorem project_comm (x : E) :
    project J g d (generator J κ H x) = generator J κ H (project J g d x) := by
  have hb := bracket_cancel J w.symm κ d x
  rw [w.decay, bracket_smul_left] at hb
  rw [project_apply, project_apply, map_smul, w.grow, smul_smul]
  congr 1
  rw [show bracket J d (generator J κ H x) = σ * bracket J d x by linarith only [hb]]
  ring

theorem centre_orth (x : E) : bracket J d (centre J g d x) = 0 := by
  have hs : ∀ y z, bracket J d (y - z) = bracket J d y - bracket J d z :=
    fun y z => inner_sub_right _ _ _
  rw [centre, hs, hs, project_bracket w.pair, project_apply, bracket_smul_right,
    bracket_self, mul_zero, sub_self, sub_self]

end Eigenpair

/-- A fixed symmetric form is a decreasing evolution with rate zero. -/
def autonomous (J : Rotation E) (κ : ℝ) (hH : Symmetric H) (a t : ℝ) :
    Evolution E a t 0 where
  J := J
  κ _ := κ
  H _ := H
  contκ := continuousOn_const
  contH := continuousOn_const
  symm _ _ := hH
  decreasing _ _ _ _ _ _ := by simp

variable [CompleteSpace E]

theorem flow_eigen {A : E →L[ℝ] E} (hA : ContinuousOn (fun _ => A) (Icc a t))
    (hx : A x = σ • x) (hr : r ∈ Icc a t) (hs : s ∈ Icc a t) :
    flow hA r s x = Real.exp (σ * (s - r)) • x := by
  let X (u : ℝ) := Real.exp (σ * (u - r)) • x
  have hX (u : ℝ) (_ : u ∈ Icc a t) : HasDerivWithinAt X (A (X u)) (Icc a t) u := by
    have hd := ((((hasDerivAt_id' u).sub_const r).const_mul σ).exp).smul_const x
    refine hd.hasDerivWithinAt.congr_deriv ?_
    unfold X
    rw [map_smul, hx, smul_smul, mul_one]
  have h₀ : X r = x := by simp [X]
  exact (congrArg (flow hA r s) h₀.symm).trans (flow_eq hA hr hX hs)

namespace Eigenpair

variable (w : Eigenpair J κ H σ g d)
variable {hL : ContinuousOn (fun _ => generator J κ H) (Icc a t)}
include w

theorem flow_project (hr : r ∈ Icc a t) (hs : s ∈ Icc a t) (x : E) :
    flow hL r s (project J g d x) = Real.exp (σ * (s - r)) • project J g d x := by
  apply flow_eigen hL _ hr hs
  rw [project_apply, map_smul, w.grow, smul_comm]

theorem flow_orth (hr : r ∈ Icc a t) (hs : s ∈ Icc a t)
    (hx : bracket J d x = 0) : bracket J d (flow hL r s x) = 0 := by
  let S := autonomous J κ w.symm a t
  have hb : bracket J (flow hL r s d) (flow hL r s x) =
      bracket J (flow hL r r d) x :=
    Evolution.flow_bracket (S.flow_orbit hr d) hr hs x
  rw [flow_self hL hr, hx, flow_eigen hL w.decay hr hs, bracket_smul_left] at hb
  exact (mul_eq_zero.mp hb).resolve_left (Real.exp_pos _).ne'

/-- Uniform forward bound on the centre, where the quadratic form is
coercive even if its minimum over the whole space is negative. -/
theorem flow_centre (hr : r ∈ Icc a t) (hs : s ∈ Icc r t) (hm : 0 < m)
    (hlo : ∀ y, bracket J d y = 0 → bracket J g y = 0 → m * ‖y‖ ^ 2 ≤ energy H y)
    (hhi : ‖H‖ ≤ M) (x : E) :
    ‖flow hL r s (centre J g d x)‖ ≤ Real.sqrt (M / m) * ‖centre J g d x‖ := by
  let S := autonomous J κ w.symm a t
  let y := centre J g d x
  have hs' := Icc_subset_Icc_left hr.1 hs
  have hy : bracket J g y = 0 := by rw [show y = _ from centre_swap J g d x]; exact w.swap.centre_orth _
  have h := (hlo (flow hL r s y) (w.flow_orth hr hs' (w.centre_orth x))
    (w.swap.flow_orth hr hs' hy)).trans
      ((S.flow_energy le_rfl hr hs y).trans (energy_upper hhi y))
  have hsq : ‖flow hL r s y‖ ^ 2 ≤ M / m * ‖y‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm, mul_comm _ m]
    exact h
  refine (Real.le_sqrt_of_sq_le hsq).trans_eq ?_
  rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

theorem flow_complement (hr : r ∈ Icc a t) (hs : s ∈ Icc a t) (x : E) :
    flow hL r s (x - project J g d x) =
      flow hL r s (centre J g d x) + Real.exp (-σ * (s - r)) • project J d g x := by
  rw [← w.swap.flow_project (hL := hL) hr hs, ← map_add, centre, sub_add_cancel]

theorem flow_decomp (hr : r ∈ Icc a t) (hs : s ∈ Icc a t) (x : E) :
    flow hL r s x = flow hL r s (centre J g d x) +
      Real.exp (-σ * (s - r)) • project J d g x +
      Real.exp (σ * (s - r)) • project J g d x := by
  rw [← w.flow_complement (hL := hL) hr hs, ← w.flow_project (hL := hL) hr hs,
    ← map_add, sub_add_cancel]

end Eigenpair
end GsqgSingular.Hyperplane
