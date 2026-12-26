/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.StripLimitMaximum
public import GsqgSingular.StripLimitZKernel

@[expose] public section

/-!
# Bounds across an inner plateau

Translation transfers the one-point comparison to an arbitrary
maximum on the lift. The lower bound uses the same translated set,
whose area is unchanged. No alignment of different strips is needed.
-/

noncomputable section
open Set MeasureTheory
open scoped Real ContDiff
namespace GsqgSingular.StripLimit
open Terminal Synthesis

variable {α δ r R : ℝ} {f : Field} {x : Point}

theorem translated_smooth (hf : SmoothPeriodic f) (x : Point) :
    SmoothPeriodic (fun z => f (x + z)) :=
  ⟨hf.1.comp (contDiff_const.add contDiff_id),fun z k => by
    simp only [← add_assoc]
    exact hf.2 (x+z) k⟩

theorem translated_Z (ha : 1 < α) (hu : α < 2) (hf : SmoothPeriodic f) (x : Point) :
    Z α (fun z => f (x + z)) = fractional α f x := by
  apply mul_left_cancel₀ (PV.normal_pos ha hu).ne'
  rw [Z,← density_integral ha hu (translated_smooth hf x),← density_integral ha hu hf]
  simp only [density,add_zero,zero_add,sub_eq_add_neg]

theorem translated_velocity (ha : 1 < α) (hu : α < 2) (hf : SmoothPeriodic f)
    {u : Point → Point} (hc : Continuous u) (hp : Periodic u) (hl : VelocityLaw α f u)
    (x : Point) : (fun z => u (x + z)) = velocity α (fun z => f (x + z)) := by
  have hg := translated_smooth hf x
  funext y
  rw [PV.velocity_eq_integral ha hu hf hc hp hl,
    PV.velocity_eq_integral ha hu hg (velocity_smooth hu.le hg).continuous
      (velocity_periodic _ _) (velocity_law hu.le hg)]
  simp only [PV.compensated,← add_sub_assoc]

/-- The constant is uniform over all points and scalar fields. -/
theorem maximum_fderiv_at (ha : 1 < α) (hu : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Field, SmoothPeriodic f →
      ∀ u : Point → Point, Continuous u → Periodic u → VelocityLaw α f u →
      ∀ x, (∀ y, f y ≤ f x) →
        fractional α f x / 2 ≤ ‖fderiv ℝ u x‖ ∧
        ‖fderiv ℝ u x‖ ≤ C * fractional α f x := by
  obtain ⟨C,hC,h⟩ := maximum_fderiv ha hu
  refine ⟨C,hC,fun f hf u hc hp hl x hm => ?_⟩
  have hg := translated_smooth hf x
  have h' := h _ hg (fun y => by rw [add_zero]; exact hm _)
    _ (velocity_smooth hu.le hg).continuous (velocity_law hu.le hg)
  rw [translated_Z ha hu hf,← translated_velocity ha hu hf hc hp hl,
    fderiv_comp_add_left,add_zero] at h'
  exact h'

private theorem radius_triangle (x y : Point) :
    PV.radius (x+y) ≤ PV.radius x + PV.radius y := by
  let u : ℂ := ⟨x.1,x.2⟩
  let v : ℂ := ⟨y.1,y.2⟩
  change PV.radius (PV.coord (u+v)) ≤ PV.radius (PV.coord u) + PV.radius (PV.coord v)
  rw [PV.radius_coord,PV.radius_coord,PV.radius_coord]
  exact norm_add_le _ _

theorem FlatDrop.translate (h : FlatDrop f δ r R) (hr : 0 < r) (hd : 0 < δ)
    (hx : PV.radius x ≤ (r/2)*δ) :
    FlatDrop (fun z => f (x + z)) δ (r/2) (R+r/2) := by
  have he := h.2.2 x (hx.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hr) hd))
  obtain ⟨E,hE,hvol,he'⟩ := h.1.2
  simp only [FlatDrop,AreaDrop,add_zero,he]
  refine ⟨⟨fun y => h.1.1 _,(fun y => x + y) ⁻¹' E,
    (measurable_const.add measurable_id) hE,?_,?_⟩,fun y => h.2.1 _,?_⟩
  · let _ : (volume : Measure Point).IsAddHaarMeasure := by
      rw [Measure.volume_eq_prod ℝ ℝ]
      infer_instance
    rw [measureReal_def,measure_preimage_add]
    exact (mul_le_mul_of_nonneg_right (half_lt_self hr).le (sq_nonneg _)).trans hvol
  · intro y hy
    refine ⟨?_,(he' _ hy).2⟩
    have ht := radius_triangle (x + y) (-x)
    rw [add_right_comm,add_neg_cancel,zero_add,PV.radius_neg] at ht
    rw [add_mul]
    exact ht.trans (add_le_add (he' _ hy).1 hx)
  · intro y hy
    refine h.2.2 _ ((radius_triangle _ _).trans_lt ?_)
    linarith only [hx,hy]

/-- Two-sided estimates for the actual fractional Laplacian on a closed
ball of radius half the guaranteed plateau size. -/
theorem FlatDrop.bounds_at (h : FlatDrop f δ r R) (ha : 1 < α) (hu : α < 2)
    (hd : 0 < δ) (hr : 0 < r) (hR : 0 < R) (hf : SmoothPeriodic f)
    (hx : PV.radius x ≤ (r/2)*δ) :
    areaConstant α (r/2) (R+r/2) * δ ^ (-α) ≤ fractional α f x ∧
      fractional α f x ≤ plateauConstant α (r/2) * δ ^ (-α) := by
  rw [← translated_Z ha hu hf]
  exact (h.translate hr hd hx).bounds ha hu hd (by positivity) (by positivity)
    (translated_smooth hf x)

end GsqgSingular.StripLimit
