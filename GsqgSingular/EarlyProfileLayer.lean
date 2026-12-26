/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfileActive

@[expose] public section

/-!
# A horizontal layer as the exact slow profile

For arbitrary strain, shear and amplitude the full compact Green
operator preserves a profile independent of the horizontal coordinate.
The proof uses the integral of the actual derivative of the scalar,
with the square cutoff and its derivative included.
-/

noncomputable section
open Set
open scoped ContDiff

namespace GsqgSingular.EarlyProfile
open GlobalEnergy (axis step jet Word SupBound)
open EarlyKernel (Kd Kd_component kdComp outer)
open PV.Convolution (square_integral component)

variable {α d S : ℝ} {f : ℝ → ℝ}

def layer (f : ℝ → ℝ) (z : Point) := f z.2

theorem layer_derivative (hf : Differentiable ℝ f) (z v : Point) (hv : v.2 = 0) :
    fderiv ℝ (layer f) z v = 0 := by
  have he := (hf z.2).hasFDerivAt.comp z (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  change fderiv ℝ (f ∘ Prod.snd) z v = _
  rw [he.fderiv,ContinuousLinearMap.comp_apply]
  change fderiv ℝ f z.2 v.2 = 0
  rw [hv,map_zero]

theorem layer_normal (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hf : ContDiff ℝ 1 f) (x : Point) : (Kd α d (layer f) x).2 = 0 := by
  have hc : ContDiff ℝ 1 (layer f) := hf.comp contDiff_snd
  change component true (Kd α d (layer f) x) = 0
  rw [Kd_component,kdComp,outer,
    square_integral ha hb zero_lt_one hd (O := .id ℝ Point) (fun _ => rfl) hc]
  have h (y) : fderiv ℝ (layer f) y (axis (!true)) = 0 :=
    layer_derivative (hf.differentiable one_ne_zero) _ _ rfl
  simp only [h,mul_zero,MeasureTheory.integral_zero]

theorem layer_transport (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hf : ContDiff ℝ 1 f) (χ b ν : ℝ → ℝ) (S : ℝ) :
    Transport S (affine χ b + background α d ν (fun _ => layer f) 0) (fun _ => layer f) := by
  intro t _ x
  have h : (affine χ b t x + background α d ν (fun _ => layer f) 0 t x).2 = 0 := by
    simp [affine,background,layer_normal ha hb hd hf]
  rw [Pi.add_apply,Pi.add_apply,layer_derivative (hf.differentiable one_ne_zero) _ _ h,neg_zero]
  exact hasDerivWithinAt_const _ _ _

theorem layer_spatial (hf : ContDiff ℝ ∞ f) (S : ℝ) (m : ℕ) :
    Spatial S m (fun _ => layer f) :=
  spatial_iff.mpr (CJets.constant (g := layer f) ((hf.comp contDiff_snd).of_le (by simp)))

theorem step_snd (hf : Differentiable ℝ f) (i : Bool) :
    step 1 i (layer f) = if i then layer (deriv f) else 0 := by
  funext z
  have he := (hf z.2).hasFDerivAt.comp z (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  change fderiv ℝ (f ∘ Prod.snd) z ((1:ℝ) • axis i) = _
  rw [he.fderiv,one_smul,ContinuousLinearMap.comp_apply]
  cases i
  · change fderiv ℝ f z.2 0 = 0
    exact map_zero _
  · rfl

theorem jet_snd (hf : ContDiff ℝ ∞ f) (w : Word) :
    jet 1 w (layer f) =
      if false ∈ w then 0 else layer (iteratedDeriv w.length f) := by
  induction w with
  | nil => simp [jet]
  | cons i w ih =>
    rw [jet, ih]
    by_cases h : false ∈ w
    · rw [ite_eq_left h, ite_eq_left (List.mem_cons_of_mem i h)]
      funext z
      simp [step]
    · rw [ite_eq_right h, step_snd (hf.differentiable_iteratedDeriv _ (by simp))]
      cases i <;> simp [h,iteratedDeriv_succ]

theorem layer_bound (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ SupBound 1 m (layer f) C := by
  obtain ⟨C,hC,h⟩ := hc.exists_bound_iteratedFDeriv hf m
  refine ⟨C+1,le_add_of_nonneg_left hC,fun w hw z => ?_⟩
  rw [jet_snd hf]
  split
  · simp only [Pi.zero_apply,abs_zero]
    positivity
  have he := h w.length hw z.2
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs] at he
  exact he.trans (le_add_of_nonneg_right zero_le_one)

end GsqgSingular.EarlyProfile
