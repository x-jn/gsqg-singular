/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.ClassicalEnergy
public import GsqgSingular.CrossFourier

@[expose] public section

/-!
# Casimirs for a classical solution with a continuous velocity

We apply the transport chain rule at fixed position and use the
divergence cancellation as a weak integral identity. No flow map or
spatial derivative of the velocity is needed.
-/

noncomputable section
open Set MeasureTheory
open scoped Topology
namespace GsqgSingular.ClassicalSolution

variable {α S t : ℝ} {f : Field} {θ : Path} {u : Velocity}

/-- A scalar integral with zero mean time derivative is constant. -/
private theorem transported_integral {F : Path}
    (hF : ContDiffOn ℝ 1 F.uncurry (Icc 0 S ×ˢ (univ : Set Point)))
    (h : ClassicalSolution α f S θ u)
    (hp : ∀ s ∈ Icc 0 S, Periodic (F s))
    (hd : ∀ s ∈ Ioo 0 S, ∀ x, HasDerivAt (fun r => F r x)
      (-(fderiv ℝ (F s) x (u s x))) s)
    (ht : t ∈ Icc 0 S) : (∫ x in cell, F t x) = ∫ x in cell, F 0 x := by
  rcases ht.1.eq_or_lt with hzero|hpos
  · rw [hzero]
  have hc := hF.continuousOn.mono (prod_mono_right (subset_univ cell))
  have hv := ((continuousOn_spatial _ hF).clm_apply h.continuous).neg.mono
    (prod_mono_right (subset_univ cell))
  let E := fun s => ∫ x in cell, F s x
  have he (s : ℝ) (hs : s ∈ Ioo 0 S) : HasDerivAt E 0 s := by
    have hs' := Ioo_subset_Icc_self hs
    have hr : ContDiff ℝ 1 (F s) := hF.comp_contDiff
      ((contDiff_const (c := s)).prodMk contDiff_id) (fun _ => ⟨hs',trivial⟩)
    have hh := EnergyUnique.deriv_integral (F := F)
      (D := fun r x => -(fderiv ℝ (F r) x (u r x))) hc hv (fun r h' x _ => hd r h' x) hs
    rw [integral_neg, CrossFourier.cancellation hr (hp _ hs')
      (h.velocity_slice hs') (h.law s hs'), neg_zero] at hh
    exact hh
  obtain ⟨_,_,heq⟩ := exists_hasDerivAt_eq_slope E (fun _ => 0) hpos
    ((EnergyUnique.continuous_integral (F := F) hc).mono (Icc_subset_Icc_right ht.2))
    (fun s hs => he s ⟨hs.1,hs.2.trans_le ht.2⟩)
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp heq.symm).resolve_right (sub_ne_zero.mpr hpos.ne'))

/-- Conservation of every continuously differentiable scalar test. -/
theorem casimir {Φ : ℝ → ℝ} (h : ClassicalSolution α f S θ u)
    (ht : t ∈ Icc 0 S) (hΦ : ContDiff ℝ 1 Φ) :
    (∫ x in cell, Φ (θ t x)) = ∫ x in cell, Φ (f x) := by
  rw [← h.initial]
  refine transported_integral (F := fun s x => Φ (θ s x)) ?_ h ?_ ?_ ht
  · exact hΦ.comp_contDiffOn h.regular
  · exact fun s hs x k => congrArg Φ (h.periodic s hs x k)
  intro s hs x
  have hs' := Ioo_subset_Icc_self hs
  have hd := (h.transport s hs' x).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have h₁ := hΦ.differentiable (by simp) (θ s x)
  have h₂ := (h.slice hs').1.differentiable (by simp) x
  apply (h₁.hasFDerivAt.comp_hasDerivAt s hd).congr_deriv
  rw [map_neg]
  exact congrArg (fun L : Point →L[ℝ] ℝ => -(L (u s x))) (fderiv_comp x h₁ h₂).symm

end GsqgSingular.ClassicalSolution
