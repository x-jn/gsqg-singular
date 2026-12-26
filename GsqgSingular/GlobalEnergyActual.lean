/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.GlobalEnergyPhysical
public import GsqgSingular.PVCommutator

@[expose] public section

/-!
# Comparison with a spatially localized stream function

The scale of the cutoff is independent of the scale δ in the energy.
The truncation is applied to the potential before taking the rotated
gradient. In particular, the resulting kernel includes the derivative
of the cutoff. Only one radial-weighted derivative bound is used here.
-/

noncomputable section
open MeasureTheory Set
open scoped Real ContDiff
namespace GsqgSingular.GlobalEnergy.Cut

abbrev Rotation := Point →L[ℝ] Point

def Valid (B : ℝ) (χ : Field) : Prop :=
  ContDiff ℝ 1 χ ∧ (∀ z, χ (-z) = χ z) ∧ (∀ z, |χ z| ≤ 1) ∧
    ∀ z, PV.radius z * ‖fderiv ℝ χ z‖ ≤ B

def constant (α B : ℝ) : ℝ :=
  max (opConstant α) (4 * ((1+B) * (6 / (α * (α-1)))))

def law (α δ : ℝ) (χ : Field) : Family := fun i =>
  PV.Convolution.action (PV.Convolution.scaled α δ χ i)

def compact (α : ℝ) (χ f : Field) : VectorField :=
  physical 1 (applied (law α 1 χ) f)

def modelVelocity (α a : ℝ) (X : VectorField) (χ q G : Field) : VectorField :=
  X + a • (Synthesis.velocity α q - compact α χ q) + a • compact α χ G

variable {α a δ B : ℝ} {q G χ : Field}

theorem operator (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ)
    (hχ : Valid B χ) (i : Bool) :
    Operator δ (constant α B) (law α δ χ i) :=
  (PV.Convolution.localized_operator ha hb hδ hχ.1 hχ.2.1 hχ.2.2.1 hχ.2.2.2 i).mono
    (le_max_right _ _)

theorem law_sub (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ)
    (hχ : Valid B χ) (hq : SmoothPeriodic q) (hG : SmoothPeriodic G) (i : Bool) :
    law α δ χ i (q-G) = law α δ χ i q - law α δ χ i G := by
  have hk := PV.Convolution.scaled_bound ha hb hδ hχ.1 hχ.2.1 hχ.2.2.1 hχ.2.2.2 i
  funext x
  rw [Pi.sub_apply]
  unfold law PV.Convolution.action
  rw [← integral_sub (PV.Convolution.action_integrable hδ hk hq x)
    (PV.Convolution.action_integrable hδ hk hG x)]
  apply integral_congr_ae
  filter_upwards with z
  simp only [Pi.sub_apply]
  ring

theorem law_scale (α δ : ℝ) (χ f : Field) (i : Bool) (x : Point) :
    law α δ χ i f x = δ ^ (α-1) * law α 1 χ i f x := by
  unfold law PV.Convolution.action
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [PV.Convolution.scaled, Real.one_rpow, one_mul]
  ring


theorem compact_sub (ha : 1 < α) (hb : α < 2)
    (hχ : Valid B χ) (hq : SmoothPeriodic q) (hG : SmoothPeriodic G) :
    compact α χ (q-G) = compact α χ q - compact α χ G := by
  funext x
  apply Prod.ext <;> simp only [compact, physical, applied, Pi.sub_apply, Prod.fst_sub,
    Prod.snd_sub, law_sub ha hb one_pos hχ hq hG, one_mul]

theorem correction (hδ : 0 < δ) (α a : ℝ) (χ f : Field) :
    factor α a δ • physical δ (applied (law α δ χ) f) = a • compact α χ f := by
  funext x
  have h (i : Bool) : factor α a δ * (δ * law α δ χ i f x) =
      a * (1 * law α 1 χ i f x) := by
    rw [law_scale α δ, one_mul, ← mul_assoc δ, ← mul_assoc, ← mul_assoc, mul_comm _ δ,
      scaling_identity hδ]
  exact Prod.ext (h false) (h true)

theorem model_identity (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ)
    (hχ : Valid B χ) (hq : SmoothPeriodic q) (hG : SmoothPeriodic G)
    (a : ℝ) (X : VectorField) :
    model α a δ X (law α δ χ) q G = modelVelocity α a X χ q G := by
  rw [model, correction hδ, compact_sub ha hb hχ hq hG, modelVelocity, active,
    smul_sub, smul_sub]
  abel

/-- Uniform bound for the entire family of rotated square cutoffs.
Neither a positive lower bound on the width nor a relation to δ enters. -/
def shape : ℝ := 2 * Classical.choose PV.Convolution.square_deriv

theorem valid_square {L : ℝ} (hL : 0 < L) {O : Rotation}
    (hO : ∀ z, PV.radius (O z) = PV.radius z) :
    Valid shape (PV.Convolution.mask L O) := by
  have hs : ContDiff ℝ 1 PV.Convolution.square :=
    PV.Convolution.square_smooth.of_le (by simp)
  refine ⟨hs.comp (L⁻¹ • O).contDiff, ?_, (fun _ => PV.Convolution.square_le _), ?_⟩
  · intro z
    simp only [PV.Convolution.mask, Function.comp_apply, map_neg, PV.Convolution.square_even]
  · apply PV.Convolution.dilation_deriv (T := L⁻¹ • O) hs
      (Classical.choose_spec PV.Convolution.square_deriv).2 (inv_pos.mpr hL)
    intro z
    change PV.radius (L⁻¹ • O z) = _
    rw [PV.Convolution.radius_smul, abs_of_pos (inv_pos.mpr hL), hO]

end GsqgSingular.GlobalEnergy.Cut
