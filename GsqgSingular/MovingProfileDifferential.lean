/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileMatrixKernel

@[expose] public section

/-!
# One-sided time derivatives of the actual Jacobian

Only the restriction to the square of influence has to be
differentiable. The uniform bound integrates the *first* moment and
does not grow with the radius of the square.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open PV MovingFrame OldField

variable {α d a b A E C t : ℝ} {U F : ℝ → Field}

theorem differentiate_integral {H G : ℝ → Point → Mat} {m : Point → ℝ}
    (hH : ∀ t ∈ Icc a b, Integrable (H t))
    (hD : ∀ z, ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => H s z) (G t z) (Icc a b) t)
    (hG : ∀ z, ∀ t ∈ Icc a b, ‖G t z‖ ≤ m z)
    (hm : Integrable m) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun s => ∫ z, H s z) (∫ z, G t z) (Icc a b) t := by
  let l := 𝓝[Icc a b \ {t}] t
  have ev : ∀ᶠ s in l, s ∈ Icc a b ∧ s ≠ t := eventually_mem_nhdsWithin
  have hsl : Tendsto (fun s => ∫ z, _root_.slope (fun r => H r z) t s) l
      (𝓝 (∫ z, G t z)) := by
    refine tendsto_integral_filter_of_dominated_convergence m ?_ ?_ hm ?_
    · filter_upwards [ev] with s hs
      simp only [slope_def_module]
      exact (Integrable.smul (s-t)⁻¹ ((hH _ hs.1).sub (hH t ht))).aestronglyMeasurable
    · filter_upwards [ev] with s hs
      refine Eventually.of_forall fun z => ?_
      have hsub := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
        (hD z) (hG z) ht hs.1
      rw [slope_def_module,norm_smul,norm_inv,inv_mul_le_iff₀
        (norm_pos_iff.mpr (sub_ne_zero.mpr hs.2)),mul_comm]
      exact hsub
    exact Eventually.of_forall fun z => hasDerivWithinAt_iff_tendsto_slope.mp (hD z _ ht)
  rw [hasDerivWithinAt_iff_tendsto_slope]
  apply hsl.congr'
  filter_upwards [ev] with s hs
  simp only [slope_def_module,integral_smul,integral_sub (hH _ hs.1) (hH _ ht)]

def response (α d : ℝ) (F : Field) : Mat := ∫ z, F z • matKernel α d (0-z)

theorem response_integrand (hd : small ≤ d)
    (h : ∀ z, (1+radius z)*‖matKernel α d z‖ ≤ C * tail α z)
    (hE : 0 ≤ E) (hC : 0 < C) {f : Field}
    (hf : ∀ z, ‖z‖ ≤ d → |f z| ≤ E*(1+|z.1|)) (z : Point) :
    ‖f z • matKernel α d (0-z)‖ ≤ E*(C*tail α (0-z)) := by
  by_cases hz : ‖z‖ ≤ d
  · rw [norm_smul,Real.norm_eq_abs]
    have hx : |z.1| ≤ radius (0-z) := by
      rw [zero_sub,radius_neg]
      exact (norm_fst_le z).trans (norm_le_radius z)
    refine (mul_le_mul_of_nonneg_right ((hf z hz).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hx) hE)) (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h _) hE
  have hz' : d < ‖(0:Point)-z‖ := by rwa [zero_sub,norm_neg,← not_le]
  rw [matKernel_zero α hd hz',smul_zero,norm_zero]
  exact mul_nonneg hE (mul_nonneg hC.le (tail_nonneg _ _))

theorem center_derivative (ha : 1 < α) (hu : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d a b A E : ℝ} {U F : ℝ → Field},
      small ≤ d → 0 ≤ E →
      (∀ t ∈ Icc a b, Uniform A (U t)) → (∀ t ∈ Icc a b, Core (U t)) →
      (∀ t ∈ Icc a b, ∀ z, ‖z‖ ≤ d →
        HasDerivWithinAt (fun s => U s z) (F t z) (Icc a b) t ∧ |F t z| ≤ E*(1+|z.1|)) →
      ∀ t ∈ Icc a b,
        HasDerivWithinAt (fun s => center α d (U s)) (response α d (F t)) (Icc a b) t ∧
        ‖response α d (F t)‖ ≤ C*E := by
  obtain ⟨C,hC,h⟩ := matKernel_moment ha
  have hp := farMass_pos ha (show 0 < small/4 by norm_num [small])
  refine ⟨C*farMass α (small/4),by positivity,?_⟩
  intro d a b A E U F hd hE hw hc hD t ht
  let H := fun s z => U s z • matKernel α d (0-z)
  let G := fun s z => F s z • matKernel α d (0-z)
  let m := fun z : Point => E*(C*tail α (0-z))
  have hd' := small_pos.trans_le hd
  have hi (s) (hs : s ∈ Icc a b) : Integrable (H s) :=
    kernel_integrable (matKernel_integrable ha hd') (hw _ hs).measurable (hw _ hs).bound 0
  have hm : Integrable m :=
    (((reflect_preserving 0).integrable_comp_of_integrable (tail_integrable ha)).const_mul C).const_mul E
  have hG (z) (s) (hs : s ∈ Icc a b) : ‖G s z‖ ≤ m z :=
    response_integrand hd (h d hd) hE hC (fun y hy => (hD _ hs y hy).2) z
  constructor
  · have h₁ (z) (s) (hs : s ∈ Icc a b) :
        HasDerivWithinAt (fun r => H r z) (G s z) (Icc a b) s := by
      by_cases hz : ‖z‖ ≤ d
      · exact (hD s hs z hz).1.smul_const (matKernel α d (0-z))
      have hz' : d < ‖(0:Point)-z‖ := by rwa [zero_sub,norm_neg,← not_le]
      simp only [H,G,matKernel_zero α hd hz',smul_zero]
      exact hasDerivWithinAt_const _ _ _
    have he (s) (hs : s ∈ Icc a b) : center α d (U s) = ∫ z, H s z :=
      jac_matrix ha hu hd' (hw _ hs) (hc _ hs) (by norm_num)
    exact (differentiate_integral hi h₁ hG hm ht).congr (fun _ hs => he _ hs) (he _ ht)
  refine (norm_integral_le_of_norm_le hm (Eventually.of_forall fun z => hG z t ht)).trans_eq ?_
  unfold m
  rw [integral_const_mul,integral_const_mul,tail_integral ha]
  ring

end GsqgSingular.MovingProfile
end
