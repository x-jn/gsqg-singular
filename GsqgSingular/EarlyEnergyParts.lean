/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyLeibniz
public import GsqgSingular.EarlyEnergyLower
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

@[expose] public section

/-!
# Integration by parts for the weighted drift

Only the scalar test needs compact support. This applies to the full
velocity, which may have a linearly growing affine part.
-/

noncomputable section
open MeasureTheory Set
open scoped Real ContDiff
namespace GsqgSingular.EarlyEnergy
attribute [local instance] planeHaar
open GlobalEnergy (axis step)

variable {Ω v f g L : Field} {B : ℝ}

theorem wpair_add (hΩ : Continuous Ω) (hf : Test f) {a b : Field}
    (ha : Continuous a) (hb : Continuous b) :
    wpair Ω f (a+b) = wpair Ω f a + wpair Ω f b :=
  probe_pair hΩ hf ha hb

theorem wpair_smul (Ω f g : Field) (c : ℝ) :
    wpair Ω f (c • g) = c * wpair Ω f g := by
  simp only [wpair, mul_smul_comm, pair_smul]

theorem wpair_mono (hΩ : Continuous Ω) (hf : Test f) (hg : Continuous g)
    (h : ∀ x, f x ≠ 0 → B ≤ g x) :
    B * area (Ω*f) ≤ wpair Ω f (g*f) := by
  unfold area wpair pair
  rw [← integral_const_mul]
  refine integral_mono ((hf.left hΩ).int_sq.const_mul _)
    ((hf.left hΩ).int_mul (hΩ.mul (hg.mul hf.cont))) ?_
  intro x
  by_cases hx : f x = 0
  · simp [hx]
  refine (mul_le_mul_of_nonneg_right (h x hx) (sq_nonneg _)).trans_eq ?_
  simp only [Pi.mul_apply]
  ring

theorem parts_coordinate (hf : Test f) (hd : ContDiff ℝ 1 f)
    (hΩ : ContDiff ℝ 1 Ω) (hv : ContDiff ℝ 1 v) (i : Bool)
    (hL : Continuous L) (he : ∀ x, step 1 i Ω x = Ω x * L x) :
    wpair Ω f (v * step 1 i f) =
      -wpair Ω f ((v*L + (1/2:ℝ) • step 1 i v)*f) := by
  let F := ((Ω*Ω)*v)*f
  let R := v*L + (1/2:ℝ) • step 1 i v
  have hF : Test F := hf.left ((hΩ.continuous.mul hΩ.continuous).mul hv.continuous)
  have hdF : ContDiff ℝ 1 F := ((hΩ.mul hΩ).mul hv).mul hd
  have hR : Continuous R := (hv.continuous.mul hL).add
    (continuous_const.mul ((hv.continuous_fderiv one_ne_zero).clm_apply continuous_const))
  have h₁ := (test_step hF hdF i).int_mul hf.cont
  have h₂ := hF.int_mul (test_step hf hd i).cont
  have h₃ := hF.int_mul hf.cont
  have hp : pair F (step 1 i f) = -pair (step 1 i F) f :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := F) (g := f) (v := (1:ℝ) • axis i) h₁ h₂ h₃
      (fun x _ => hdF.differentiable one_ne_zero x)
      (fun x _ => hd.differentiable one_ne_zero x)
  have hA : pair F (step 1 i f) = wpair Ω f (v * step 1 i f) := by
    simp only [pair, F, wpair, Pi.mul_apply, mul_assoc, mul_comm, mul_left_comm]

  have hB : pair (step 1 i F) f = pair F (step 1 i f) + 2 * wpair Ω f (R*f) := by
    have hh := (hf.left hΩ.continuous).int_mul
      (hΩ.continuous.mul (hR.mul hf.cont))
    unfold wpair pair
    rw [← integral_const_mul, ← integral_add h₂ (hh.const_mul 2)]
    congr 1
    funext x
    have dΩ := hΩ.differentiable one_ne_zero
    have df := hd.differentiable one_ne_zero
    have dv := hv.differentiable one_ne_zero
    unfold F R
    rw [step_mul ((dΩ.mul dΩ).mul dv) df, step_mul (dΩ.mul dΩ) dv, step_mul dΩ dΩ]
    simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, he]
    ring
  rw [hB, hA] at hp
  change wpair Ω f (v * step 1 i f) = -wpair Ω f (R*f)
  linarith only [hp]

end GsqgSingular.EarlyEnergy
