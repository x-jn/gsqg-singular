/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TerminalArea
public import GsqgSingular.FlowReflection

@[expose] public section

/-!
# A quantitative terminal test in material coordinates

If a material label P is close to a linear map D on the square of radius
4δ, δ‖D‖ = w, a square of area 4δ² lands in the annulus w ≤ ‖P‖ ≤ 5w.
The target may be a single transverse coordinate, so this includes strip
profiles without a choice of angle for the output. The final statements
apply this geometry to the actual inverse flow of a closed solution.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff

namespace GsqgSingular.Terminal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {α t S a w δ : ℝ} {f : Field} {θ : Path} {u : Velocity}

theorem norm_witness (D : Point →L[ℝ] E) :
    ∃ v : Point, ‖v‖ ≤ 1 ∧ ‖D‖ ≤ ‖D v‖ := by
  obtain ⟨v, hv, hm⟩ := (isCompact_closedBall (0 : Point) 1).exists_isMaxOn
    ⟨0, by simp⟩ D.continuous.norm.continuousOn
  refine ⟨v, by simpa [mem_closedBall] using hv, ?_⟩
  exact ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _)
    (fun x hx => hm (by simpa [mem_closedBall] using hx.le))

def box (p : Point) (δ : ℝ) : Set Point :=
  Icc (p.1 - δ) (p.1 + δ) ×ˢ Icc (p.2 - δ) (p.2 + δ)

theorem box_measurable (p : Point) (δ : ℝ) : MeasurableSet (box p δ) :=
  measurableSet_Icc.prod measurableSet_Icc

theorem box_area (p : Point) (hδ : 0 < δ) : volume.real (box p δ) = 4 * δ^2 := by
  rw [box, Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Icc_of_le (by linarith),
    Real.volume_real_Icc_of_le (by linarith)]
  ring

theorem box_norm {p x : Point} (h : x ∈ box p δ) : ‖x - p‖ ≤ δ := by
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := h
  simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, max_le_iff, abs_le]
  constructor <;> constructor <;> linarith

theorem radius_le_six {x : Point} (hδ : 0 < δ) (hx : ‖x‖ ≤ 4 * δ) :
    PV.radius x ≤ 6 * δ := by
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff] at hx
  rw [PV.radius, PV.sqLen, Real.sqrt_le_iff]
  have h₁ : x.1 ^ 2 ≤ (4 * δ)^2 := sq_le_sq.mpr (hx.1.trans (le_abs_self _))
  have h₂ : x.2 ^ 2 ≤ (4 * δ)^2 := sq_le_sq.mpr (hx.2.trans (le_abs_self _))
  exact ⟨by positivity, by nlinarith [sq_nonneg δ]⟩

theorem linear_box {D : Point →L[ℝ] E}
    (hδ : 0 < δ) (he : δ * ‖D‖ = w) :
    ∃ p : Point, ∀ x ∈ box p δ, ‖x‖ ≤ 4 * δ ∧ 2 * w ≤ ‖D x‖ ∧ ‖D x‖ ≤ 4 * w := by
  obtain ⟨v, hv, hd⟩ := norm_witness D
  let p := (3 * δ) • v
  have hp : ‖p‖ ≤ 3 * δ := by
    unfold p
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by positivity) hv
  have hDp : 3 * w ≤ ‖D p‖ := by
    unfold p
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ← he, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  refine ⟨p, ?_⟩
  intro x hx
  have hxp := box_norm hx
  have hx' : ‖x‖ ≤ 4 * δ := by linarith [norm_sub_norm_le x p]
  have hd' : ‖D x - D p‖ ≤ ‖D‖ * δ := by
    rw [← map_sub]
    exact (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left hxp (norm_nonneg _))
  have hl : ‖D p‖ - ‖D x‖ ≤ ‖D‖ * δ :=
    (norm_sub_norm_le _ _).trans ((norm_sub_rev _ _).le.trans hd')
  have hu := (D.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx' (norm_nonneg _))
  exact ⟨hx', by linarith, by linarith⟩

theorem annulus_box {P : Point → E} {D : Point →L[ℝ] E}
    (hδ : 0 < δ) (he : δ * ‖D‖ = w)
    (herr : ∀ x, ‖x‖ ≤ 4 * δ → ‖P x - D x‖ ≤ w) :
    ∃ p : Point, ∀ x ∈ box p δ, ‖x‖ ≤ 4 * δ ∧ w ≤ ‖P x‖ ∧ ‖P x‖ ≤ 5 * w := by
  obtain ⟨p,hp⟩ := linear_box hδ he
  refine ⟨p, ?_⟩
  intro x hx
  obtain ⟨hx',hl,hu⟩ := hp x hx
  have hl' := (norm_sub_norm_le (D x) (P x)).trans ((norm_sub_rev _ _).le.trans (herr x hx'))
  have hu' := (norm_sub_norm_le (P x) (D x)).trans (herr x hx')
  exact ⟨hx', by linarith, by linarith⟩

theorem linearization_error {P : Point → E} {D : Point →L[ℝ] E}
    (hδ : 0 < δ) (he : δ * ‖D‖ = w)
    (hP : Differentiable ℝ P) (h₀ : P 0 = 0)
    (hosc : ∀ x, ‖x‖ ≤ 4 * δ → ‖fderiv ℝ P x - D‖ ≤ ‖D‖ / 4) :
    ∀ x, ‖x‖ ≤ 4 * δ → ‖P x - D x‖ ≤ w := by
  intro x hx
  have h := (convex_closedBall (0 : Point) (4 * δ)).norm_image_sub_le_of_norm_fderiv_le'
    (fun y _ => hP y) (fun y hy => hosc y (by simpa [mem_closedBall] using hy))
    (mem_closedBall_self (by positivity)) (show x ∈ closedBall 0 (4 * δ) by
      simpa [mem_closedBall] using hx)
  rw [h₀, sub_zero, sub_zero] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hx (show 0 ≤ ‖D‖ / 4 by positivity)).trans_eq
    (by rw [← he]; ring))

theorem areaDrop_of_profile {P : Point → E} {D : Point →L[ℝ] E}
    (hδ : 0 < δ) (he : δ * ‖D‖ = w)
    (herr : ∀ x, ‖x‖ ≤ 4 * δ → ‖P x - D x‖ ≤ w)
    (hm : ∀ x, f x ≤ f 0)
    (hdrop : ∀ x, ‖x‖ ≤ 4 * δ → w ≤ ‖P x‖ → ‖P x‖ ≤ 5 * w → a / 2 ≤ f 0 - f x) :
    AreaDrop f a δ 4 6 := by
  obtain ⟨p, hp⟩ := annulus_box hδ he herr
  refine ⟨hm, box p δ, box_measurable _ _, (box_area p hδ).ge, ?_⟩
  intro x hx
  obtain ⟨h₁, h₂, h₃⟩ := hp x hx
  exact ⟨radius_le_six hδ h₁, hdrop x h₁ h₂ h₃⟩

open TorusFlow

theorem inverse_transport (h : Solves α f S θ u) (ht : t ∈ Icc 0 S) (x : Point) :
    θ t x = f (back (of_solves h) t x) := by
  rw [back_eq _ ht]
  have he := flow_transport h ⟨t,ht⟩ (start (of_solves h)) x
  exact he.symm.trans (congrFun h.initial _)

theorem transported_drop {p : Point → E} {D : Point →L[ℝ] E}
    (ha : 1 < α) (hb : α ≤ 2) (h : Solves α f S θ u) (ht : t ∈ Icc 0 S)
    (heven : ∀ x, f (-x) = f x) (hm : ∀ x, f x ≤ f 0)
    (hδ : 0 < δ) (he : δ * ‖D‖ = w)
    (herr : ∀ x, ‖x‖ ≤ 4 * δ → ‖p (back (of_solves h) t x) - D x‖ ≤ w)
    (hdrop : ∀ y, w ≤ ‖p y‖ → ‖p y‖ ≤ 5 * w → a / 2 ≤ f 0 - f y) :
    AreaDrop (θ t) a δ 4 6 := by
  have h₀ := FlowReflection.origin_value ha hb h heven ht
  refine areaDrop_of_profile (P := p ∘ back (of_solves h) t) hδ he herr ?_ ?_
  · intro x
    rw [h₀, inverse_transport h ht]
    exact hm _
  intro x _ hl hu
  rw [h₀, inverse_transport h ht]
  exact hdrop _ hl hu

/-- A one-quarter relative derivative oscillation suffices on the square
of radius 4δ. The label p may take values in any real normed space. -/
theorem transported_drop_of_derivative {p : Point → E} {D : Point →L[ℝ] E}
    (ha : 1 < α) (hb : α ≤ 2) (h : Solves α f S θ u) (ht : t ∈ Icc 0 S)
    (heven : ∀ x, f (-x) = f x) (hm : ∀ x, f x ≤ f 0)
    (hδ : 0 < δ) (he : δ * ‖D‖ = w)
    (hp : Differentiable ℝ p) (hp₀ : p 0 = 0)
    (hosc : ∀ x, ‖x‖ ≤ 4 * δ →
      ‖fderiv ℝ (p ∘ back (of_solves h) t) x - D‖ ≤ ‖D‖ / 4)
    (hdrop : ∀ y, w ≤ ‖p y‖ → ‖p y‖ ≤ 5 * w → a / 2 ≤ f 0 - f y) :
    AreaDrop (θ t) a δ 4 6 := by
  have hs : ContDiff ℝ ∞ (back (of_solves h) t) :=
    (back_smooth (of_solves h) h.velocitySmooth).comp_contDiff
      ((contDiff_const (c := t)).prodMk contDiff_id) (fun _ => ⟨ht,trivial⟩)
  have hz : (p ∘ back (of_solves h) t) 0 = 0 := by
    rw [Function.comp_apply, back_eq _ ht, FlowReflection.origin_fixed ha hb h heven, hp₀]
  exact transported_drop ha hb h ht heven hm hδ he
    (linearization_error hδ he (hp.comp (hs.differentiable (by simp))) hz hosc) hdrop

end GsqgSingular.Terminal
