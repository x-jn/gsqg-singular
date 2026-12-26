/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TerminalLayer
public import GsqgSingular.MovingFrame

@[expose] public section

/-!
# The normalized comparison rectangle and the physical area loss

The estimate uses only the error on a fixed rectangle. The linear map is
the actual rotation and dilation from the moving frame. No selection of a
point or angle in the infinite limit is necessary.
-/

noncomputable section
open Set MeasureTheory
namespace GsqgSingular.TrialGap
open MovingFrame

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

def test : Set Point := Icc (-1:ℝ) 1 ×ˢ Icc (3/2:ℝ) 2

theorem test_compact : IsCompact test := isCompact_Icc.prod isCompact_Icc

theorem test_area : volume.real test = 1 := by
  rw [test, Measure.volume_eq_prod, measureReal_prod_prod,
    Real.volume_real_Icc_of_le (by norm_num), Real.volume_real_Icc_of_le (by norm_num)]
  norm_num

def axes (e : Point) (δ : ℝ) : Mat := δ • rotation e

theorem axes_apply (e : Point) (δ : ℝ) (x : Point) :
    axes e δ x = δ • rotation e x := rfl

variable {e : Point} {δ : ℝ} {f : Field}

theorem det (he : dot e e = 1) (δ : ℝ) : (axes e δ).det = δ^2 := by
  have h := rotation_det he
  rw [FlowJacobian.det_eq] at h ⊢
  simp only [axes_apply, FlowJacobian.wedge, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  unfold FlowJacobian.wedge at h
  linear_combination δ^2 * h


theorem radius (he : dot e e = 1) (hδ : 0 < δ) {x : Point} (hx : x ∈ test) :
    PV.radius (axes e δ x) ≤ 3*δ := by
  have h : PV.sqLen (axes e δ x) = δ^2*(x.1^2 + x.2^2) := by
    simp only [axes_apply, rotation_apply, PV.sqLen,
      Prod.smul_fst, Prod.smul_snd,smul_eq_mul]
    unfold dot at he
    linear_combination δ^2*(x.1^2+x.2^2) * he
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := hx
  have hx' : x.1^2 + x.2^2 ≤ 9 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂),
      mul_nonneg (sub_nonneg.mpr h₃) (sub_nonneg.mpr h₄)]
  rw [PV.radius, Real.sqrt_le_iff, h]
  exact ⟨by positivity, (mul_le_mul_of_nonneg_left hx' (sq_nonneg δ)).trans_eq (by ring)⟩

theorem image_measurable (he : dot e e = 1) (hδ : 0 < δ) {s : Set Point}
    (hs : MeasurableSet s) : MeasurableSet (axes e δ '' s) := by
  let B : Mat := δ⁻¹ • transpose e
  have h : axes e δ '' s = B ⁻¹' s := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change δ⁻¹ • transpose e (δ • rotation e y) ∈ s
      rwa [map_smul, transpose_rotation he, inv_smul_smul₀ hδ.ne']
    · intro hx
      refine ⟨B x,hx,?_⟩
      change δ • rotation e (δ⁻¹ • transpose e x) = x
      rw [map_smul,rotation_transpose he,smul_inv_smul₀ hδ.ne']
  rw [h]
  exact B.continuous.measurable hs


theorem image_area (he : dot e e = 1) (δ : ℝ) (s : Set Point) :
    volume.real (axes e δ '' s) = δ^2 * volume.real s := by
  have hd : LinearMap.det (axes e δ).toLinearMap = δ^2 := det he δ
  rw [measureReal_def,Measure.addHaar_image_continuousLinearMap,hd,
    abs_of_nonneg (sq_nonneg _), ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
  rfl

def small (f : Field) (e : Point) (δ : ℝ) : Prop :=
  (∫ z in test, (f (axes e δ z)) ^ 2) ≤ 1/8

theorem loss (he : dot e e = 1) (hδ : 0 < δ) (hc : Continuous f)
    (hmax : ∀ x, f x ≤ f 0) (h₀ : f 0 = 1) (h : small f e δ) :
    Terminal.AreaDrop f 1 δ (1/2) 3 := by
  unfold small at h
  let k := f ∘ axes e δ
  have hk : Continuous k := hc.comp (axes e δ).continuous
  obtain ⟨G,hG,hm,hV,hk'⟩ := Terminal.good_set (A := test) (e := k)
    (w := 1/2) (V := 1/2) (by norm_num) (by norm_num) test_compact.measurableSet
    (by rw [test_area]; norm_num) hk.measurable
    ((hk.pow 2).continuousOn.integrableOn_compact test_compact)
    (h.trans_eq (by norm_num))
  refine ⟨hmax,_,image_measurable he hδ hm,?_,?_⟩
  · rw [image_area he, mul_comm (1/2:ℝ)]
    exact mul_le_mul_of_nonneg_left hV (sq_nonneg _)
  · rintro x ⟨z,hz,rfl⟩
    refine ⟨radius he hδ (hG hz),?_⟩
    have hz' : f (axes e δ z) ≤ 1 / 2 := hk' z hz
    linarith

end GsqgSingular.TrialGap
