/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileMatrix
public import GsqgSingular.GlobalEnergyPassive
public import GsqgSingular.GraphLevelTransfer

@[expose] public section

/-!
# Velocity and matrix continuity on the first plateau

A fixed-order estimate off the support suffices. The input norm is a
supremum bound on values and never a derivative of the scalar.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set MeasureTheory MovingFrame Synthesis
open scoped Real ContDiff

variable {α δ η : ℝ} {g h : Field} {x : Point}

def jac (α : ℝ) (g : Field) : Mat := fderiv ℝ (velocity α g) 0

theorem jac_sub (hu : α ≤ 2) (hg : SmoothPeriodic g) (hh : SmoothPeriodic h) :
    jac α (g-h) = jac α g - jac α h := by
  unfold jac
  rw [GlobalEnergy.sub_velocity hu hg hh]
  exact fderiv_sub ((velocity_smooth hu hg).differentiable (by simp) _)
    ((velocity_smooth hu hh).differentiable (by simp) _)

theorem jac_smul (hu : α ≤ 2) (hg : SmoothPeriodic g) (a : ℝ) :
    jac α (a • g) = a • jac α g := by
  unfold jac
  rw [GlobalEnergy.velocity_smul hu hg a,fderiv_const_smul_field]
  rfl

theorem jac_bound (ha : 1 < α) (hu : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ η : ℝ}, 0 < δ → 0 ≤ η →
      ∀ {g : Field}, SmoothPeriodic g → (∀ y, |g y| ≤ η * δ^α) →
      (∀ y : Point, |y.2| ≤ 17/20 * δ → g y = g 0) →
      ‖jac α g‖ ≤ C*η := by
  obtain ⟨C,hC,h⟩ := PV.Convolution.plateau_scaled ha hu 1
  refine ⟨C,hC,?_⟩
  intro δ η hδ hη g hg hb h₀
  have hf : ∀ y : Point, PV.radius (y-0) ≤ δ/4 → g y = g 0 := by
    intro y hy
    rw [sub_zero] at hy
    apply h₀
    exact (show |y.2| ≤ ‖y‖ from norm_snd_le y).trans
      ((PV.norm_le_radius y).trans (hy.trans (by linarith)))
  have h₁ : ‖fderiv ℝ (fun z => (velocity α g z).1) 0‖ ≤ C*η := by
    simpa [PV.Convolution.component,norm_iteratedFDeriv_one] using h δ hδ g hg η hb 0 hf false
  have h₂ : ‖fderiv ℝ (fun z => (velocity α g z).2) 0‖ ≤ C*η := by
    simpa [PV.Convolution.component,norm_iteratedFDeriv_one] using h δ hδ g hg η hb 0 hf true
  have hd := ((velocity_smooth hu.le hg).differentiable (by simp) 0).hasFDerivAt
  rw [hd.fst.fderiv] at h₁
  rw [hd.snd.fderiv] at h₂
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  exact max_le (ContinuousLinearMap.le_of_opNorm_le _ h₁ v)
    (ContinuousLinearMap.le_of_opNorm_le _ h₂ v)

theorem jac_diff_bound (ha : 1 < α) (hu : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ η : ℝ}, 0 < δ → 0 ≤ η →
      ∀ {g h : Field}, SmoothPeriodic g → SmoothPeriodic h → (∀ y, |g y - h y| ≤ η) →
      (∀ y : Point, |y.2| ≤ 17/20 * δ → g y = h y) →
      ‖jac α (δ^α • g) - jac α (δ^α • h)‖ ≤ C*η := by
  obtain ⟨C,hC,hc⟩ := jac_bound ha hu
  refine ⟨C,hC,?_⟩
  intro δ η hδ hη g h hg hh hb hz
  have hg' := GlobalEnergy.smul_reg hg (δ^α)
  have hh' := GlobalEnergy.smul_reg hh (δ^α)
  rw [← jac_sub hu.le hg' hh']
  apply hc hδ hη (GlobalEnergy.sub_reg hg' hh')
  · intro y
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,← mul_sub,abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hδ α)]
    rw [mul_comm η]
    exact mul_le_mul_of_nonneg_left (hb y) (by positivity)
  · intro y hy
    simp only [Pi.sub_apply,Pi.smul_apply,hz y hy,hz 0 (by simp; positivity),sub_self]

def Axis (g : Field) : Prop := ∀ x y : Point, x.2 = y.2 → g x = g y

private theorem axis_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Point → E} (h : Differentiable ℝ F)
    (he : ∀ x y : Point, x.2 = y.2 → F x = F y) (x : Point) :
    fderiv ℝ F x (1,0) = 0 := by
  let r := fun t : ℝ => (t+x.1,x.2)
  have hr : HasDerivAt r ((1,0) : Point) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).add_const x.1).prodMk (hasDerivAt_const _ x.2)
  have hw := (h (r 0)).hasFDerivAt.comp_hasDerivAt 0 hr
  have heq : F ∘ r = (fun _ => F x) := funext fun t => he (r t) x rfl
  rw [heq] at hw
  simpa only [r,zero_add] using hw.unique (hasDerivAt_const (0 : ℝ) (F x))

theorem Axis.vertical (ha : 1 < α) (hu : α < 2) (hg : SmoothPeriodic g)
    (h : Axis g) (x : Point) : (velocity α g x).2 = 0 := by
  have ht := GraphLevel.torus_kernel ha hu
  have hi : Axis (potential α g) := by
    intro x y hxy
    rw [← ht.synthesize hg,← ht.synthesize hg]
    exact setIntegral_congr_fun measurableSet_Icc fun z _ =>
      congrArg (Riesz.periodicGreen α z * ·) (h (x-z) (y-z) (by simp [hxy]))
  rw [velocity_as_potential hu.le hg]
  exact axis_zero ((potential_regular hu.le hg).1.differentiable (by simp)) hi x

theorem Axis.jac_first (ha : 1 < α) (hu : α < 2) (hg : SmoothPeriodic g)
    (h : Axis g) : jac α g (1,0) = 0 := by
  have hc := velocity_smooth hu.le hg
  apply axis_zero (hc.differentiable (by simp))
  intro x y hxy
  have he := PV.velocity_eq_integral ha hu hg hc.continuous
    (velocity_periodic _ _) (velocity_law hu.le hg)
  rw [he x,he y]
  refine congrArg (PV.coefficient α • ·) (integral_congr_ae (Filter.Eventually.of_forall fun z => ?_))
  rw [PV.compensated,PV.compensated,h x y hxy,h (x-z) (y-z) (by simp [hxy])]

def driftCost (α : ℝ) := |PV.coefficient α| * PV.farMass α (1/5)

theorem driftCost_pos (ha : 1 < α) (hu : α < 2) : 0 < driftCost α :=
  mul_pos (abs_pos.mpr (PV.coefficient_neg ha hu).ne) (PV.farMass_pos ha (by norm_num))

theorem velocity_diff_bound (ha : 1 < α) (hu : α < 2) (hδ : 0 < δ) (hη : 0 ≤ η)
    (hg : SmoothPeriodic g) (hh : SmoothPeriodic h) (hb : ∀ y, |g y - h y| ≤ η)
    (hz : ∀ y : Point, |y.2| ≤ 17/20 * δ → g y = h y) (hx : |x.2| ≤ 13/20 * δ) :
    ‖velocity α (δ^α • g) x - velocity α (δ^α • h) x‖ ≤ driftCost α * η * δ := by
  have hg' := GlobalEnergy.smul_reg hg (δ^α)
  have hh' := GlobalEnergy.smul_reg hh (δ^α)
  rw [← Pi.sub_apply,← GlobalEnergy.sub_velocity hu.le hg' hh']
  refine (PV.separated_velocity ha hu (R := δ*(1/5)) (by positivity)
    (GlobalEnergy.sub_reg hg' hh') x (B := η*δ^α) (by positivity) ?_ ?_).trans_eq ?_
  · intro z h
    have hn : |z.2| ≤ δ*(1/5) :=
      (show |z.2| ≤ ‖z‖ from norm_snd_le z).trans ((PV.norm_le_radius z).trans h)
    have hh : |(x-z).2| ≤ 17/20*δ :=
      (abs_sub _ _).trans (by linarith)
    simp only [Pi.sub_apply,Pi.smul_apply,hz (x-z) hh,sub_self]
  · intro z _
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,← mul_sub,abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hδ α)]
    rw [mul_comm η]
    exact mul_le_mul_of_nonneg_left (hb _) (by positivity)
  · have he : δ^α * δ^(1-α) = δ := by
      rw [← Real.rpow_add hδ,show α+(1-α) = 1 by ring,Real.rpow_one]
    unfold driftCost PV.farMass
    rw [Real.mul_rpow hδ.le (by norm_num)]
    linear_combination (|PV.coefficient α| * η * (2*Real.pi) *
      (1/5:ℝ)^(1-α) / (α-1)) * he

theorem vertical_bound (ha : 1 < α) (hu : α < 2) (hδ : 0 < δ) (hη : 0 ≤ η)
    (hg : SmoothPeriodic g) (hh : SmoothPeriodic h) (hb : ∀ y, |g y - h y| ≤ η)
    (hz : ∀ y : Point, |y.2| ≤ 17/20 * δ → g y = h y) (hx : |x.2| ≤ 13/20 * δ)
    (haxis : Axis h) :
    |(velocity α (δ^α • g) x).2| ≤ driftCost α * η * δ := by
  have h₀ := haxis.vertical ha hu hh x
  have h₁ := (norm_snd_le _).trans (velocity_diff_bound ha hu hδ hη hg hh hb hz hx)
  simpa only [Prod.snd_sub,GlobalEnergy.velocity_smul hu.le hh,Pi.smul_apply,
    Prod.smul_snd,h₀,smul_zero,sub_zero,Real.norm_eq_abs] using h₁

end GsqgSingular.FirstProfile
