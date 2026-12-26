/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileAssembly

@[expose] public section

/-!
# Static entries of the physical matrix

Spatial differentiation commutes with the scalar potential. This gives
the static entries from potential integrals of two smooth densities and
does not require a pointwise Hessian for the Green kernel.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Synthesis
open scoped ContDiff

variable {g h : Field} {α δ f : ℝ}

def Dx (g : Field) : Field := fun x => fderiv ℝ g x (1,0)
def Dy (g : Field) : Field := fun x => fderiv ℝ g x (0,1)

theorem potential_smul (hu : α ≤ 2) (hg : SmoothPeriodic g) (a : ℝ) :
    potential α (a • g) = a • potential α g := by
  have h := GlobalEnergy.smul_reg hg a
  have h₁ := potential_regular hu h
  have h₂ := GlobalEnergy.smul_reg (potential_regular hu hg) a
  refine FourierUnique.fourier_injective h₁.1.continuous h₂.1.continuous h₁.2 h₂.2 ?_
  intro k
  rw [Synthesis.potential_law hu h]
  change _ * fourier (fun x => a * g x) k = fourier (fun x => a * potential α g x) k
  rw [Constant.fourier_scale,Constant.fourier_scale,Synthesis.potential_law hu hg]
  ring

theorem dx_potential (hu : α ≤ 2) (hg : SmoothPeriodic g) :
    Dx (potential α g) = potential α (Dx g) := by
  have h := potential_regular hu hg
  have hh := Decay.smooth_periodic_deriv hg (1,0)
  have h₁ := Decay.smooth_periodic_deriv h (1,0)
  have h₂ := potential_regular hu hh
  refine FourierUnique.fourier_injective h₁.1.continuous h₂.1.continuous h₁.2 h₂.2 ?_
  intro k
  unfold Dx
  rw [Synthesis.potential_law hu hh, FourierDeriv.fourier_fst (h.1.of_le (by simp)) h.2,
    FourierDeriv.fourier_fst (hg.1.of_le (by simp)) hg.2,Synthesis.potential_law hu hg]
  ring

theorem dy_potential (hu : α ≤ 2) (hg : SmoothPeriodic g) :
    Dy (potential α g) = potential α (Dy g) := by
  have h := potential_regular hu hg
  have hh := Decay.smooth_periodic_deriv hg (0,1)
  have h₁ := Decay.smooth_periodic_deriv h (0,1)
  have h₂ := potential_regular hu hh
  refine FourierUnique.fourier_injective h₁.1.continuous h₂.1.continuous h₁.2 h₂.2 ?_
  intro k
  unfold Dy
  rw [Synthesis.potential_law hu hh, FourierDeriv.fourier_snd (h.1.of_le (by simp)) h.2,
    FourierDeriv.fourier_snd (hg.1.of_le (by simp)) hg.2,Synthesis.potential_law hu hg]
  ring

theorem dx_smul (a : ℝ) (g : Field) : Dx (a • g) = a • Dx g := by
  funext x
  rw [Dx,fderiv_const_smul_field]
  rfl

theorem dy_smul (a : ℝ) (g : Field) : Dy (a • g) = a • Dy g := by
  funext x
  rw [Dy,fderiv_const_smul_field]
  rfl

theorem velocity_x (hu : α ≤ 2) (hg : SmoothPeriodic g) (z : Point) :
    (velocity α g z).1 = -(potential α (Dy g) z) := by
  rw [velocity_as_potential hu hg,← dy_potential hu hg]
  rfl

theorem velocity_y (hu : α ≤ 2) (hg : SmoothPeriodic g) (z : Point) :
    (velocity α g z).2 = potential α (Dx g) z := by
  rw [velocity_as_potential hu hg,← dx_potential hu hg]
  rfl

theorem waveShear_potential (hu : α ≤ 2) (hg : SmoothPeriodic g)
    (hd : Dx (Dx g) = (-(f/δ)^2) • g) :
    waveShear α δ g = -(f/δ)^2 * potential α (δ^α • g) 0 := by
  let G := δ^α • g
  have h := GlobalEnergy.smul_reg hg (δ^α)
  have he : Dx (Dx G) = (-(f/δ)^2) • G := by
    unfold G
    rw [dx_smul,dx_smul,hd,smul_comm (δ^α) (-(f/δ)^2)]
  have hh : SmoothPeriodic (Dx G) := Decay.smooth_periodic_deriv h _
  have hy : (fun z => (velocity α G z).2) = potential α (Dx G) := funext (velocity_y hu h)
  have H := ((velocity_smooth hu h).differentiable (by simp) (0 : Point)).hasFDerivAt
  change (fderiv ℝ (velocity α G) 0 (1,0)).2 = _
  have hv : (fderiv ℝ (velocity α G) 0 (1,0)).2 = Dx (fun z => (velocity α G z).2) 0 := by
    rw [Dx,H.snd.fderiv]
    rfl
  rw [hv,hy,dx_potential hu hh,he,potential_smul hu h]
  rfl

theorem baseShear_deriv (hu : α ≤ 2) (hδ : 0 < δ) (hg : SmoothPeriodic g)
    (hh : SmoothPeriodic h) (hd : Dy g = (-δ⁻¹) • h) :
    HasDerivAt (fun y : ℝ => (δ^2)⁻¹ * potential α (δ^α • h) (0,δ*y))
      (baseShear α δ g) 0 := by
  let G := δ^α • g
  have hG : SmoothPeriodic G := GlobalEnergy.smul_reg hg (δ^α)
  have hv (z : Point) : (velocity α G z).1 = δ⁻¹ * potential α (δ^α • h) z := by
    rw [velocity_x hu hG]
    unfold G
    rw [dy_smul,hd,smul_comm (δ^α) (-δ⁻¹),
      potential_smul hu (GlobalEnergy.smul_reg hh (δ^α))]
    simp
  have hh' : HasDerivAt (fun y => ((0:ℝ),δ*y)) ((0,δ) : Point) 0 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_const_mul δ)
  have he := ((((velocity_smooth hu hG).differentiable (by simp) ((0:ℝ),δ*0)).hasFDerivAt
    ).fst.comp_hasDerivAt 0 hh').const_mul δ⁻¹
  have h₁ : (fun y : ℝ => δ⁻¹ * (velocity α G (0,δ*y)).1) =
      (fun y => (δ^2)⁻¹ * potential α (δ^α • h) (0,δ*y)) := by
    funext y
    rw [hv]
    field_simp
  rw [← h₁]
  refine he.congr_deriv ?_
  rw [mul_zero,show ((0:ℝ),δ) = δ • ((0,1) : Point) by ext <;> simp,
    map_smul,smul_eq_mul,inv_mul_cancel_left₀ hδ.ne']
  rfl

end GsqgSingular.FirstProfile
