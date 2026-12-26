/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszPlaneDifference

@[expose] public section

/-!
# The full-plane transform before periodization

The first integration is horizontal. At horizontal frequency zero
the two vertical terms remain paired throughout the computation.
-/

noncomputable section
open Set Filter MeasureTheory Real
namespace GsqgSingular.Riesz

variable {α v q : ℝ}

theorem phase_eq (k : Mode) (z : Point) :
    Shift.phase k z = wave k.1 z.1 * wave k.2 z.2 := by
  rw [Shift.phase,wave,wave,← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem section_translate (ha : 1 < α) (hb : α < 2) (κ h : ℝ) (hv : v ≠ 0) :
    Integrable (fun x => wave κ x * (G α (x-h) v:ℂ)) ∧
    (∫ x, wave κ x * (G α (x-h) v:ℂ)) = wave κ h * (block (α-1) κ v:ℂ) := by
  let F := fun x => wave κ x * (G α x v:ℂ)
  have he : (fun x => wave κ x * (G α (x-h) v:ℂ)) = fun x => wave κ h * F (x-h) := by
    ext1 x
    rw [wave_sub κ x h,mul_assoc]
  rw [he,integral_const_mul,integral_sub_right_eq_self F]
  exact ⟨((horizontal_integrable ha hb κ hv).comp_sub_right h).const_mul _,by
    rw [show (∫ x, F x) = _ from horizontal ha hb κ hv]; rfl⟩

private def rowTransform (q κ η : ℝ) (w : Point) (v : ℝ) : ℂ :=
  wave η v * ((block q κ v:ℂ) - wave κ w.1 * (block q κ (v-w.2):ℂ))

private theorem row_eq (ha : 1 < α) (hb : α < 2) (w : Point) (k : Mode) :
    (fun y => ∫ x, (planeDiff α w (x,y):ℂ) * Shift.phase k (x,y)) =ᵐ[volume]
      rowTransform (α-1) k.1 k.2 w := by
  filter_upwards [volume.ae_ne (0:ℝ),volume.ae_ne w.2] with y hy hy'
  have ht := section_translate ha hb k.1 w.1 (sub_ne_zero.mpr hy')
  calc
    _ = ∫ x, wave k.2 y * (wave k.1 x * (G α x y:ℂ) -
          wave k.1 x * (G α (x-w.1) (y-w.2):ℂ)) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [phase_eq,planeDiff,Complex.ofReal_sub]
      ring
    _ = _ := by
      rw [integral_const_mul,integral_sub (horizontal_integrable ha hb _ hy) ht.1,
        ht.2,horizontal ha hb _ hy]
      rfl

private theorem row_transform (hq : q ∈ Ioo (0:ℝ) 1) (κ η : ℝ) (w : Point) :
    (∫ v, rowTransform q κ η w v) =
      (1 - wave κ w.1 * wave η w.2) * (multiplier q κ η:ℂ) := by
  by_cases hk : κ = 0
  · subst κ
    have he : rowTransform q 0 η w = fun v => -(wave η v * (diffBlock q 0 w.2 v:ℂ)) := by
      ext1 v
      simp only [rowTransform,diffBlock,Complex.ofReal_sub,
        show wave 0 w.1 = 1 by simp [wave]]
      ring
    rw [he,integral_neg,diffBlock_transform hq,show wave 0 w.1 = 1 by simp [wave]]
    ring
  · have he : rowTransform q κ η w = fun v => wave η v * (block q κ v:ℂ) -
        wave κ w.1 * (wave η v * (block q κ (v-w.2):ℂ)) := by
      ext1 v
      unfold rowTransform
      ring
    have ht := block_translate hq hk η w.2
    rw [he,integral_sub (block_transform_integrable hq hk _) (ht.1.const_mul _),
      integral_const_mul,ht.2,block_transform hq hk]
    ring

theorem planeDiff_transform (ha : 1 < α) (hb : α < 2) (w : Point) (k : Mode) :
    (∫ z, (planeDiff α w z:ℂ) * Shift.phase k z) =
      (1 - Shift.phase k w) * (symbol α k:ℂ) := by
  have hq : α-1 ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hi := phase_integrable (planeDiff_integrable ha hb w).1 k
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod_symm _ hi,integral_congr_ae (row_eq ha hb w k),
    row_transform hq,multiplier_mode,phase_eq]

end GsqgSingular.Riesz
