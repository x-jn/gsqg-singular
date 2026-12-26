/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldPlaneWave
public import GsqgSingular.GraphKernelStrip

@[expose] public section

/-!
# Exterior gradient on a slab

The finite vertical thickness of the input gives an additional inverse
power of the cutoff size, including for a nonperiodic input.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open PV OldField
open PV.Convolution (component correction correction_derivative correction_derivative_zero
  exteriorVelocity exterior_smooth exterior_fderiv)

variable {α d A R : ℝ} {f : Field}

abbrev slab := GraphKernel.strip

def Thin (f : Field) : Prop := ∀ y : Point, 3 < |y.2| → f y = 0

theorem slab_eq : slab = (volume : Measure Point).restrict
    (univ ×ˢ Icc (-3:ℝ) 3) := by
  rw [Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ]

theorem slab_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Point → E} (h : ∀ y : Point, 3 < |y.2| → F y = 0) :
    (∫ y, F y) = ∫ y, F y ∂slab := by
  rw [slab_eq]
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => h y ?_
  exact lt_of_not_ge fun he => hy ⟨mem_univ _,abs_le.mp he⟩

theorem slab_integrable {E : Type*} [NormedAddCommGroup E]
    {F : Point → E} (h : ∀ y : Point, 3 < |y.2| → F y = 0) :
    Integrable F slab ↔ Integrable F := by
  rw [slab_eq]
  exact integrableOn_iff_integrable_of_support_subset fun y hy =>
    ⟨mem_univ _,abs_le.mp (le_of_not_gt fun hz => hy (h y hz))⟩

def tailK (α : ℝ) := 6 * (2 * (1 + 1 / (α+2-1))) * (1/2:ℝ)^(-1-α)

theorem tailK_pos (ha : 1 < α) : 0 < tailK α := by
  have h : 0 < α+2-1 := by linarith
  unfold tailK
  positivity

theorem tailK_integral (ha : 1 < α) (hd : 0 < d) :
    (∫ y : Point, GraphKernel.tail (α+2) (d/2) y.1 ∂slab) =
    tailK α * d^(-1-α) := by
  rw [GraphKernel.integral_tail (by linarith : 1 < α+2) (half_pos hd),
    GraphKernel.tailMass,tailK,show (1:ℝ)-(α+2) = -1-α by ring,
    show d/2 = 1/2*d by ring,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) hd.le]
  ring

theorem slab_pointwise (ha : 1 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℝ}, 0 < d → ∀ i y,
      ‖fderiv ℝ (correction α 1 d identityMap i) (-y)‖ ≤
      C * GraphKernel.tail (α+2) (d/2) y.1 := by
  obtain ⟨C,hC,h⟩ := correction_derivative ha 1
  refine ⟨C,hC,fun {d} hd i y => ?_⟩
  rw [← norm_iteratedFDeriv_one]
  by_cases hy : radius (-y) < d/2
  · rw [correction_derivative_zero α hd identity_radius i 1 hy,norm_zero,GraphKernel.tail]
    positivity
  have hy' := le_of_not_gt hy
  have ht : max (d/2) ‖y.1‖ ≤ radius (-y) := by
    refine max_le hy' ?_
    rw [radius_neg]
    exact (norm_fst_le _).trans (norm_le_radius _)
  refine (h _ hd _ identity_radius i _ ((half_pos hd).trans_le hy')).trans ?_
  rw [GraphKernel.tail,show (-1:ℝ)-(α+((1:ℕ):ℝ)) = -(α+2) by push_cast; ring]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity) ht (by linarith)) hC.le

theorem slab_gradient (ha : 1 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d A : ℝ} {f : Field}, 0 < d → Uniform A f → Thin f →
      ‖fderiv ℝ (exteriorVelocity α d identityMap f) 0‖ ≤ C*A*d^(-1-α) := by
  obtain ⟨C,hC,h⟩ := slab_pointwise ha
  have hK := tailK_pos ha
  refine ⟨C * tailK α,by positivity,fun {d A f} hd hf hs => ?_⟩
  have hA := hf.nonneg
  have hi : Integrable (fun y : Point => GraphKernel.tail (α+2) (d/2) y.1) slab :=
    (GraphKernel.tail_mass (by linarith : 1 < α+2) (half_pos hd)).1.comp_fst _
  have hx := ((exterior_smooth ha hd identity_radius hf.measurable hf.bound).differentiable
    (by simp) 0).hasFDerivAt
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
  have hv (i : Bool) :
      ‖fderiv ℝ (fun z => component i (exteriorVelocity α d identityMap f z)) 0 v‖ ≤
        C * tailK α * A * d ^ (-1-α) * ‖v‖ := by
    rw [exterior_fderiv ha hd identity_radius hf.measurable hf.bound]
    rw [slab_integral (F := fun y => f y * fderiv ℝ (correction α 1 d identityMap i)
      (0-y) v) (fun y hy => by rw [hs y hy,zero_mul])]
    refine (norm_integral_le_of_norm_le ((hi.const_mul (A*C)).mul_const ‖v‖)
      (Eventually.of_forall fun y => ?_)).trans_eq ?_
    · rw [norm_mul,Real.norm_eq_abs (f y),zero_sub]
      refine (mul_le_mul (hf.bound y) (ContinuousLinearMap.le_of_opNorm_le _
        (h hd i y) v) (norm_nonneg _) hA).trans_eq ?_
      ring
    · rw [integral_mul_const,integral_const_mul,tailK_integral ha hd]
      ring
  have h₁ := hv false
  have h₂ := hv true
  simp only [component,Bool.false_eq_true,ite_false,ite_true] at h₁ h₂
  rw [hx.fst.fderiv] at h₁
  rw [hx.snd.fderiv] at h₂
  rw [Prod.norm_def]
  exact max_le h₁ h₂

end GsqgSingular.MovingProfile
end
