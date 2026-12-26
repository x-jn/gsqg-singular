/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.HyperplaneGrowth
public import GsqgSingular.PropagatorDuhamel

@[expose] public section

/-!
# Backward bounds for the frozen group

Bracket conservation transports a normal in the opposite direction.
This transfers the forward estimate to the backward evolution with
the same polynomial prefactor.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set MeasureTheory Propagator Hyperplane

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {a b t r u A : ℝ}

/-- A bound on the forward segment also controls its inverse. -/
theorem reverse_segment (T : Evolution V a b t) (hr : r ∈ Icc a b) (hu : u ∈ Icc a b)
    (h : ∀ v, ‖flow T.contA u r v‖ ≤ A * ‖v‖) (x : V) :
    ‖flow T.contA r u x‖ ≤ A * ‖x‖ := by
  let y := flow T.contA r u x
  have he := Evolution.flow_bracket (T.flow_orbit hr x) hu hr (T.J.op y)
  rw [flow_self T.contA hr] at he
  have hi : ‖y‖ ^ 2 ≤ A * ‖x‖ * ‖y‖ := by
    calc
      _ = |bracket T.J x (flow T.contA u r (T.J.op y))| := by
        rw [he,bracket_normal,abs_of_nonneg (sq_nonneg _)]
      _ ≤ ‖x‖ * ‖flow T.contA u r (T.J.op y)‖ := abs_bracket_le _ _ _
      _ ≤ ‖x‖ * (A * ‖T.J.op y‖) := mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)
      _ = _ := by rw [Rotation.norm,mul_left_comm,← mul_assoc]
  by_cases hx : x = 0
  · rw [hx,map_zero,norm_zero,mul_zero]
  rw [sq] at hi
  exact le_of_mul_le_mul_right hi (norm_pos_iff.mpr (flow_ne_zero T.contA hr hu hx))

theorem frozen_reverse {κ σ C D : ℝ} {H : Pair V →L[ℝ] Pair V}
    {J : Rotation (Pair V)} {g d : Pair V} (w : Unstable J κ H σ g d C D)
    (hA : ContinuousOn (fun _ => generator J κ H) (Icc a (0:ℝ)))
    (hr : r ∈ Icc a 0) (hu : u ∈ Icc a 0) (hur : u ≤ r) (x : Pair V) :
    ‖flow hA r u x‖ ≤ 2*C*(1-a)*Real.exp (σ*(r-u))*‖x‖ := by
  have h := reverse_segment (autonomous J κ w.symm a 0) hr hu
    (w.weak hA hu (show r ∈ Icc u 0 from ⟨hur,hr.2⟩)) x
  refine h.trans ?_
  have ht : 1 + (r-u) ≤ 1-a := by linarith only [hr.2,hu.1]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht (mul_nonneg zero_le_two w.base))
      (Real.exp_pos _).le) (norm_nonneg _)

end GsqgSingular.WeightedStep
