/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.StripLimitMoment
public import GsqgSingular.MovingFrame

@[expose] public section

/-!
# The angular tensor of the velocity gradient at a maximum

The two coordinate directions are assembled before estimating the
singular integral. This retains both the radial and the trace-free
angular contributions of its signed kernel.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
namespace GsqgSingular.StripLimit.MaxKernel
open PV PV.Convolution GlobalEnergy Synthesis Terminal MovingFrame

variable {α : ℝ} {f : Field} {u : Point → Point}

private theorem sq_deriv (z : Point) :
    HasFDerivAt sqLen ((2 * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (2 * z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  have h₁ : HasFDerivAt (@Prod.fst ℝ ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) z := hasFDerivAt_fst
  have h₂ : HasFDerivAt (@Prod.snd ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) z := hasFDerivAt_snd
  unfold sqLen
  simpa only [Nat.reduceSub,pow_one,nsmul_eq_mul,Nat.cast_ofNat] using!
    (h₁.pow 2).add (h₂.pow 2)

private theorem pow_eq (α : ℝ) (z : Point) :
    radius z ^ (-2-α) = sqLen z ^ ((-2-α)/2) := by
  rw [radius,Real.sqrt_eq_rpow,← Real.rpow_mul
    (show 0 ≤ sqLen z from add_nonneg (sq_nonneg _) (sq_nonneg _)),
    show (1/(2:ℝ)) * (-2-α) = (-2-α)/2 by ring]

private def perp (i : Bool) : Point →L[ℝ] ℝ :=
  if i then ContinuousLinearMap.fst ℝ ℝ ℝ else -(ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem perp_apply (i : Bool) (x : Point) : perp i x = component i (J x) := by
  cases i <;> rfl

private theorem physical_eq (α : ℝ) (i : Bool) :
    physicalKernel α i =
      fun z => PV.coefficient α * (((fun w => sqLen w ^ ((-2-α)/2)) * (perp i : Field)) z) := by
  funext z
  rw [physicalKernel_eq,Pi.mul_apply,perp_apply,← pow_eq]
  cases i <;> simp [component,kernel,J_apply]

def weight (α : ℝ) (f : Field) (y : Point) := (α * PV.normal α)⁻¹ * deficit α f y

def angular (α : ℝ) (y v w : Point) :=
  dot (J v) w - (2+α) * (dot y v / sqLen y) * dot (J y) w

def paired (α : ℝ) (f : Field) (v w y : Point) :=
  moment α f false v y * w.1 + moment α f true v y * w.2

theorem moment_eq (α : ℝ) (f : Field) (i : Bool) (v y : Point) :
    moment α f i v y = weight α f y *
      (component i (J v) - (2+α) * (dot y v / sqLen y) * component i (J y)) := by
  by_cases hy : y = 0
  · simp [hy,moment,weight,deficit]
  have hy' : 0 < sqLen y := Real.sqrt_pos.mp (Terminal.radius_pos hy)
  have hneg : sqLen (-y) = sqLen y := by simp [sqLen]
  have h₀ : sqLen (-y) ≠ 0 := by rw [hneg]; exact hy'.ne'
  let p := (-2-α)/2
  have hp := (((sq_deriv (-y)).rpow_const (p := p) (Or.inl h₀)).mul
    (perp i).hasFDerivAt).const_mul (PV.coefficient α)
  rw [moment,physical_eq,hp.fderiv]
  change (f y - f 0) * (PV.coefficient α * (sqLen (-y) ^ p * perp i v +
    perp i (-y) * ((p * sqLen (-y) ^ (p-1)) *
    (2 * (-y).1 * v.1 + 2 * (-y).2 * v.2)))) = _
  rw [hneg,Real.rpow_sub_one hy'.ne',map_neg,perp_apply,perp_apply,Prod.fst_neg,Prod.snd_neg,
    weight,deficit,pow_eq,PV.coefficient,dot]
  unfold p
  ring

theorem paired_eq (α : ℝ) (f : Field) (v w y : Point) :
    paired α f v w y = weight α f y * angular α y v w := by
  simp only [paired, moment_eq, angular, dot, component,Bool.false_eq_true,ite_false,ite_true]
  ring

theorem weight_integral (ha : 1 < α) (hu : α < 2) (hf : SmoothPeriodic f)
    (hm : ∀ x, f x ≤ f 0) :
    Integrable (weight α f) ∧ (∫ y, weight α f y) = Z α f / α := by
  refine ⟨(deficit_integrable ha hu hf hm).const_mul _,?_⟩
  unfold weight
  rw [integral_const_mul,deficit_integral ha hu hf hm]
  have hn := PV.normal_pos ha hu
  have ha' := zero_lt_one.trans ha
  field_simp

theorem paired_integral (ha : 1 < α) (hu : α < 2) (hf : SmoothPeriodic f)
    (hm : ∀ x, f x ≤ f 0) (hc : Continuous u) (hp : Periodic u) (hl : VelocityLaw α f u)
    (v w : Point) : Integrable (paired α f v w) ∧
      dot (fderiv ℝ u 0 v) w = ∫ y, paired α f v w y := by
  have he : u = velocity α f := FourierUnique.velocity_unique hc
    (velocity_smooth hu.le hf).continuous hp (velocity_periodic _ _) hl (velocity_law hu.le hf)
  have hd : DifferentiableAt ℝ u 0 := he.symm ▸ (velocity_smooth hu.le hf).differentiable (by simp) 0
  obtain ⟨hi,h₁⟩ := moment_formula ha hu hf hm hc hp hl false v
  obtain ⟨hj,h₂⟩ := moment_formula ha hu hf hm hc hp hl true v
  simp only [component,Bool.false_eq_true,ite_false,ite_true] at h₁ h₂
  rw [fderiv.fst hd] at h₁
  rw [fderiv.snd hd] at h₂
  refine ⟨(hi.mul_const w.1).add (hj.mul_const w.2),?_⟩
  unfold paired
  rw [integral_add (hi.mul_const w.1) (hj.mul_const w.2),integral_mul_const,integral_mul_const,
    ← h₁,← h₂]
  rfl

end GsqgSingular.StripLimit.MaxKernel
