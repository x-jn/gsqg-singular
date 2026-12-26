/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelResidual

@[expose] public section

/-!
# Exterior fields defined only near the moving levels

The exterior velocity at a point off all sheets can be set to any value.
Both the time derivative and the full spatial gradient vanish there.
-/

noncomputable section
open Set
namespace GsqgSingular.GraphLevel.Admissible

variable {e t M ν χ β : ℝ} {p lam : ℝ → ℝ} {I : Set ℝ} {Z : Event → ℝ}
  {K : ℝ → ℝ → ℝ} {Ψ R : Field} (A : Admissible e I p Z)
include A

theorem off_sheet_derivatives (hi : UniqueDiffOn ℝ I) (hl : ContDiffOn ℝ 1 lam I)
    (ht : t ∈ I) (z : Point)
    (hoff : ∀ y ∈ bands e, z.2 ≠ y + Z ((t,lam t*z.1),y)) :
    let w := W p lam Z
    HasDerivWithinAt (fun r => slice w r z) 0 I t ∧ fderiv ℝ (slice w t) z = 0 := by
  intro w
  have hw : ContDiffOn ℝ 1 w (cylinder I) := A.W_C1 hi hl
  have hd := (hw.differentiableOn one_ne_zero ((t,z.1),z.2)
    ⟨⟨ht,trivial⟩,trivial⟩).hasFDerivWithinAt
  have he : fderivWithin ℝ w (cylinder I) ((t,z.1),z.2) = 0 := A.off_sheet hi hl ht hoff
  constructor
  · rw [he] at hd
    exact hd.comp_hasDerivWithinAt (t := cylinder I) t
      ((((hasDerivAt_id' t).prodMk (hasDerivAt_const t z.1)).prodMk
        (hasDerivAt_const t z.2)).hasDerivWithinAt) (fun _ h => ⟨⟨h,trivial⟩,trivial⟩)
  · apply ContinuousLinearMap.ext
    intro u
    rw [slice_derivative hw ht,he]
    rfl

theorem sheet_residual (hi : UniqueDiffOn ℝ I) (hl : ContDiffOn ℝ 1 lam I)
    (hn : Normalized e p) (hK : StripKernel K) (ht : t ∈ I)
    (hl0 : lam t ≠ 0) (hl' : HasDerivWithinAt lam (-2*χ*lam t) I t)
    (hm : 0 ≤ M) (hM : HorizontalBound I e Z t M)
    (hlev : ResidualEquation I e K p lam Z t ν β Ψ R)
    (z : Point) (dΨ : Point →L[ℝ] ℝ)
    (hΨ : ∀ y ∈ bands e, z.2 = y + Z ((t,lam t*z.1),y) → HasFDerivAt Ψ dΨ z)
    (r : ℝ) (hr : ∀ y ∈ bands e, z.2 = y + Z ((t,lam t*z.1),y) → r = R (lam t*z.1,y)) :
    let w := W p lam Z
    let u := drift K (slice w t) ν χ β z dΨ
    let g := fderiv ℝ (slice w t) z
    HasDerivWithinAt (fun s => slice w s z) (-r * g (0,1) - g u) I t := by
  intro w u g
  by_cases h : ∃ y ∈ bands e, z.2 = y + Z ((t,lam t*z.1),y)
  · obtain ⟨y,hy,hY⟩ := h
    rw [hr y hy hY]
    exact (A.transport_residual hi hl hn hK ht hl0 hl' hm hM hlev z dΨ
      (fun _ _ => hΨ y hy hY)).1 y hy hY
  · push Not at h
    obtain ⟨hd,hg⟩ := A.off_sheet_derivatives hi hl ht z h
    have h₀ : g = 0 := hg
    have he (p : Point) : (0 : Point →L[ℝ] ℝ) p = 0 := rfl
    rw [h₀,he,he,mul_zero,sub_zero]
    exact hd

theorem sheet_transport (hi : UniqueDiffOn ℝ I) (hl : ContDiffOn ℝ 1 lam I)
    (hn : Normalized e p) (hK : StripKernel K) (ht : t ∈ I)
    (hl0 : lam t ≠ 0) (hl' : HasDerivWithinAt lam (-2*χ*lam t) I t)
    (hm : 0 ≤ M) (hM : HorizontalBound I e Z t M)
    (hlev : GraphEquation I e K p lam Z t ν β Ψ)
    (z : Point) (dΨ : Point →L[ℝ] ℝ)
    (hΨ : ∀ y ∈ bands e, z.2 = y + Z ((t,lam t*z.1),y) → HasFDerivAt Ψ dΨ z) :
    let w := W p lam Z
    let u := drift K (slice w t) ν χ β z dΨ
    HasDerivWithinAt (fun s => slice w s z) (-(fderiv ℝ (slice w t) z u)) I t := by
  simpa only [neg_zero,zero_mul,zero_sub] using A.sheet_residual hi hl hn hK ht hl0 hl' hm hM
    (residual_zero.mpr hlev) z dΨ hΨ 0 (fun _ _ _ => rfl)

end GsqgSingular.GraphLevel.Admissible
