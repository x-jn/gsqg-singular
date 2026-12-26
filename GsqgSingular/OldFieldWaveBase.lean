/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldWindowKernel
public import GsqgSingular.OldFieldH3
public import GsqgSingular.EarlyStretch

@[expose] public section

/-!
# Regularized plane velocities of bounded profiles

The bounds hold for merely measurable profiles. We use this operator
only where the scalar is constant in a fixed neighborhood, so that the
regularization agrees there with the original kernel.
-/

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace GsqgSingular.OldField
open MovingFrame PV
open PV.Convolution (exterior_incompressible exterior_symmetry exterior_derivative_bound
  exteriorVelocity component)

variable {α A B C r : ℝ} {f g : Field} {U : Point → Point}

structure Uniform (A : ℝ) (f : Field) : Prop where
  measurable : Measurable f
  bound : ∀ z, |f z| ≤ A

namespace Uniform

theorem nonneg (h : Uniform A f) : 0 ≤ A := (abs_nonneg _).trans (h.bound 0)

theorem add (h : Uniform A f) (k : Uniform B g) : Uniform (A+B) (f+g) :=
  ⟨h.measurable.add k.measurable,fun z => (abs_add_le _ _).trans (add_le_add (h.bound z) (k.bound z))⟩

theorem smul (h : Uniform A f) (r : ℝ) : Uniform (|r| * A) (r • f) := by
  refine ⟨measurable_const.mul h.measurable,fun z => ?_⟩
  change |r*f z| ≤ _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h.bound z) (abs_nonneg _)

theorem sub (h : Uniform A f) (k : Uniform B g) (hs : ∀ z, |f z - g z| ≤ C) :
    Uniform C (f-g) := ⟨h.measurable.sub k.measurable,hs⟩

theorem smooth (h : Uniform A f) (ha : 1 < α) : ContDiff ℝ ∞ (safe α f) :=
  safe_smooth ha h.measurable h.bound

theorem odd (h : Uniform A f) (ha : 1 < α) (he : ∀ z, f (-z) = f z) :
    Solenoidal (safe α f) :=
  Solenoidal.of_div (h.smooth ha) (exterior_symmetry _ _ _ he)
    (exterior_incompressible ha small_pos identity_radius h.measurable h.bound)

theorem shift (h : Uniform A f) (a : Point) : Uniform A (fun x => f (x+a)) :=
  ⟨h.measurable.comp (measurable_id.add measurable_const), fun _ => h.bound _⟩

end Uniform

theorem safe_add (ha : 1 < α) (hf : Uniform A f) (hg : Uniform B g) :
    safe α (f+g) = safe α f + safe α g := by
  obtain ⟨_,_,_,_,h⟩ := kernels ha
  funext x
  have he (i : Bool) : component i (safe α (f+g) x) =
      component i (safe α f x) + component i (safe α g x) := by
    simp only [safe_component,applyKernel,Pi.add_apply,add_smul]
    exact integral_add (kernel_integrable (h i).1.integrable hf.measurable hf.bound x)
      (kernel_integrable (h i).1.integrable hg.measurable hg.bound x)
  exact Prod.ext (he false) (he true)

theorem safe_sub (ha : 1 < α) (hf : Uniform A f) (hg : Uniform B g) :
    safe α (f-g) = safe α f - safe α g := by
  have hu : Uniform (A+B) (f-g) :=
    hf.sub hg fun z => (abs_sub _ _).trans (add_le_add (hf.bound z) (hg.bound z))
  have h := safe_add ha hu hg
  rw [sub_add_cancel] at h
  exact eq_sub_iff_add_eq.mpr h.symm

theorem safe_smul (α r : ℝ) (f : Field) : safe α (r • f) = r • safe α f := by
  funext x
  have he (i : Bool) : component i (safe α (r • f) x) = r • component i (safe α f x) := by
    simp only [safe_component,applyKernel,Pi.smul_apply,smul_assoc,integral_smul]
  exact Prod.ext (he false) (he true)

theorem safe_shift (α : ℝ) (f : Field) (a : Point) :
    safe α (fun x => f (x+a)) = fun x => safe α f (x+a) := by
  funext x
  have h (z : Point) : x-z+a = x+a-z := by abel
  simp only [safe,exteriorVelocity,h]

theorem safe_deriv_bound (ha : 1 < α) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : ℝ} {f : Field}, Uniform A f →
      ∀ x, ‖iteratedFDeriv ℝ n (safe α f) x‖ ≤ C*A := by
  obtain ⟨B,hB,h⟩ := exterior_derivative_bound ha n
  have hα : 1 < α+n := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hR := div_pos small_pos (show (0:ℝ) < 4 by norm_num)
  refine ⟨B * farMass (α+n) (small/4),mul_pos hB (farMass_pos hα hR),
    fun {A f} hf x => ?_⟩
  have hu := vector_bound (hf.smooth ha) n (x := x) zero_lt_one
    (B := A*(B*farMass (α+n) (small/4))) (fun i => by
      rw [one_mul]
      exact h small small_pos _ identity_radius _ hf.measurable _ hf.bound i x)
  rw [one_mul,mul_comm A] at hu
  exact hu

structure Control (α C : ℝ) : Prop where
  pos : 0 < C
  value : ∀ {A f}, Uniform A f → ∀ x, ‖safe α f x‖ ≤ C*A
  gradient : ∀ {A f}, Uniform A f → ∀ x, ‖fderiv ℝ (safe α f) x‖ ≤ C*A
  change : ∀ {A f}, Uniform A f → ∀ x y,
    ‖fderiv ℝ (safe α f) y - fderiv ℝ (safe α f) x‖ ≤ C*A*‖y-x‖

theorem control (ha : 1 < α) : ∃ C, Control α C := by
  obtain ⟨B,hB,h₀⟩ := safe_deriv_bound ha 0
  obtain ⟨C,hC,h₁⟩ := safe_deriv_bound ha 1
  obtain ⟨D,hD,h₂⟩ := safe_deriv_bound ha 2
  refine ⟨B+C+D,by positivity,?_,?_,?_⟩
  · intro A f hf x
    rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
    exact (h₀ hf x).trans (mul_le_mul_of_nonneg_right (by linarith) hf.nonneg)
  · intro A f hf x
    rw [← norm_iteratedFDeriv_one]
    exact (h₁ hf x).trans (mul_le_mul_of_nonneg_right (by linarith) hf.nonneg)
  · intro A f hf x y
    refine (convex_univ (𝕜 := ℝ) (E := Point)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => ((hf.smooth ha).fderiv_right (m := ∞) (by simp)).differentiable
        (by simp) z) (fun z _ => ?_) (mem_univ x) (mem_univ y)
    rw [second_of_iterated]
    exact (h₂ hf z).trans (mul_le_mul_of_nonneg_right (by linarith) hf.nonneg)

theorem Control.error (h : Control α C) (ha : 1 < α) (hf : Uniform A f) (hg : Uniform B g)
    (he : ∀ z, |f z - g z| ≤ r) (x : Point) :
    ‖safe α f x - safe α g x‖ ≤ C*r ∧
      ‖fderiv ℝ (safe α f) x - fderiv ℝ (safe α g) x‖ ≤ C*r := by
  have h₀ := h.value (hf.sub hg he) x
  have h₁ := h.gradient (hf.sub hg he) x
  rw [safe_sub ha hf hg] at h₀ h₁
  rw [fderiv_sub ((hf.smooth ha).differentiable (by simp) x)
    ((hg.smooth ha).differentiable (by simp) x)] at h₁
  exact ⟨h₀,h₁⟩

theorem Solenoidal.deriv_even (h : Solenoidal U) (x : Point) :
    fderiv ℝ U (-x) = fderiv ℝ U x := by
  have hx := (h.smooth.differentiable (by simp) x).hasFDerivAt.neg
  have hy := (h.smooth.differentiable (by simp) (-x)).hasFDerivAt.comp x
    (hasFDerivAt_id x).neg
  have he : U ∘ Neg.neg = -U := funext h.odd
  rw [he] at hy
  apply ContinuousLinearMap.ext
  intro v
  have hh := DFunLike.congr_fun (hy.unique hx) v
  change fderiv ℝ U (-x) (-v) = -fderiv ℝ U x v at hh
  rwa [map_neg,neg_inj] at hh

end GsqgSingular.OldField
end
