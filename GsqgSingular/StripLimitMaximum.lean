/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.StripLimitMaximumCore

@[expose] public section

/-!
# Pointwise comparison at a scalar maximum

At a global maximum, all four entries of the velocity derivative are
controlled by the positive fractional Laplacian at the same point. The
constant does not depend on a scale, a high norm or the size of a
plateau. The periodic lift contributes across the whole plane.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
namespace GsqgSingular.StripLimit
open PV PV.Convolution GlobalEnergy Synthesis Terminal

variable {α d B : ℝ} {f : Field} {u : Point → Point}

namespace MaxKernel

theorem correction_bound (ha : 1 < α) :
    ∃ B : ℝ, 0 < B ∧ ∀ d, 0 < d → ∀ i : Bool, ∀ z : Point, 0 < radius z →
      ‖fderiv ℝ (correction α 1 d identity i) z‖ ≤ B * radius z ^ (-2-α) := by
  obtain ⟨B,hB,h⟩ := correction_derivative ha 1
  refine ⟨B,hB,fun d hd i z hz => ?_⟩
  have hi := h d hd identity identity_radius i z hz
  rw [norm_iteratedFDeriv_one, show (-1:ℝ)-(α+((1:ℕ):ℝ)) = -2-α by push_cast; ring] at hi
  exact hi

theorem exterior_bound (ha : 1 < α) (hu : α < 2) (hf : SmoothPeriodic f)
    (hm : ∀ x, f x ≤ f 0) (hd : 0 < d)
    (hB : ∀ i : Bool, ∀ z : Point, 0 < radius z →
      ‖fderiv ℝ (correction α 1 d identity i) z‖ ≤ B * radius z ^ (-2-α))
    (i j : Bool) :
    |entry (exteriorVelocity α d identity (fun x => f x - f 0)) i j| ≤
      B * (PV.normal α * Z α f) := by
  let g : Field := fun x => f x - f 0
  have hg : SmoothPeriodic g :=
    sub_reg hf (g := fun _ => f 0) ⟨contDiff_const,fun _ _ => rfl⟩
  obtain ⟨A,hA⟩ := periodic_bounded hg
  have hb (y : Point) :
      ‖g y * fderiv ℝ (correction α 1 d identity i) (0-y) (axis j)‖ ≤
        B * deficit α f y := by
    by_cases hy : y = 0
    · simp [hy,g,deficit]
    have hr := Terminal.radius_pos hy
    have h₁ := hB i (-y) (by rwa [radius_neg])
    rw [radius_neg] at h₁
    have h₂ := (fderiv ℝ (correction α 1 d identity i) (-y)).le_opNorm (axis j)
    rw [show ‖axis j‖ = 1 by cases j <;> simp [axis,Prod.norm_def], mul_one] at h₂
    rw [zero_sub, norm_mul, show ‖g y‖ = f 0 - f y by
      rw [Real.norm_eq_abs, show g y = f y - f 0 by rfl, abs_of_nonpos (sub_nonpos.mpr (hm y)),
        neg_sub], deficit]
    refine (mul_le_mul_of_nonneg_left (h₂.trans h₁) (sub_nonneg.mpr (hm y))).trans_eq ?_
    ring
  have hv := norm_integral_le_of_norm_le ((deficit_integrable ha hu hf hm).const_mul B)
    (Eventually.of_forall hb)
  rw [integral_const_mul, deficit_integral ha hu hf hm, Real.norm_eq_abs] at hv
  rw [entry, exterior_fderiv ha hd identity_radius hg.1.continuous.measurable hA]
  exact hv

theorem norm_bound (hc : ContDiff ℝ ∞ u) (hB : 0 ≤ B)
    (h : ∀ i j, |entry u i j| ≤ B) : ‖fderiv ℝ u 0‖ ≤ 2 * B := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have hcomp (i : Bool) :
      ‖fderiv ℝ (fun y => component i (u y)) 0 x‖ ≤ 2 * B * ‖x‖ := by
    rw [EnergyUnique.gradient_components, Real.norm_eq_abs]
    have h₁ := mul_le_mul (norm_fst_le x) (h i false) (abs_nonneg _) (norm_nonneg _)
    have h₂ := mul_le_mul (norm_snd_le x) (h i true) (abs_nonneg _) (norm_nonneg _)
    rw [Real.norm_eq_abs] at h₁ h₂
    exact (abs_add_le _ _).trans (by
      rw [abs_mul,abs_mul]
      exact (add_le_add h₁ h₂).trans_eq (by ring))
  have h₁ := hcomp false
  have h₂ := hcomp true
  simp only [component,Bool.false_eq_true,ite_false,ite_true] at h₁ h₂
  rw [fderiv.fst (hc.differentiable (by simp) 0)] at h₁
  rw [fderiv.snd (hc.differentiable (by simp) 0)] at h₂
  rw [Prod.norm_def]
  exact max_le h₁ h₂

end MaxKernel

open MaxKernel

/-- A uniform two-sided comparison at every smooth global maximum placed
at the origin. The velocity need only be continuous with the correct
Fourier coefficients on the fundamental cell. -/
theorem maximum_fderiv (ha : 1 < α) (hu : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Field, SmoothPeriodic f → (∀ x, f x ≤ f 0) →
      ∀ u : Point → Point, Continuous u → VelocityLaw α f u →
        Z α f / 2 ≤ ‖fderiv ℝ u 0‖ ∧ ‖fderiv ℝ u 0‖ ≤ C * Z α f := by
  obtain ⟨B,hB,h⟩ := correction_bound ha
  have hn := PV.normal_pos ha hu
  refine ⟨2 * B * PV.normal α,by positivity,fun f hf hm u hc hl => ⟨?_,?_⟩⟩
  · linarith only [(le_abs_self _).trans (abs_Z_le_fderiv ha hu.le hf hc hl)]
  let g : Field := fun x => f x - f 0
  have hg : SmoothPeriodic g :=
    sub_reg hf (g := fun _ => f 0) ⟨contDiff_const,fun _ _ => rfl⟩
  have hZ := Z_nonneg ha hu hf hm
  rw [fderiv_zero_eq hu.le hg hc (Shift.velocity_sub_const hf.1.continuous hl (f 0)),
    show 2 * B * PV.normal α * Z α f = 2 * (B * (PV.normal α * Z α f)) by ring]
  refine norm_bound (velocity_smooth hu.le hg) (by positivity) fun i j => ?_
  refine le_of_tendsto (entry_limit ha hu hg i j).abs ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact exterior_bound ha hu hf hm hd (h d hd) i j

end GsqgSingular.StripLimit
