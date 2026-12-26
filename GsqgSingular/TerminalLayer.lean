/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TerminalProfile

@[expose] public section

/-!
# Local L² errors at the end of a layer

Two alternatives suffice. The error can be measured on a predicted
scalar deficit or on the transported material label. In the second
case the scalar can be a sum of arbitrary profiles with a common
maximum, and only one profile needs a quantitative drop.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal

namespace GsqgSingular.Terminal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {α t S a w δ : ℝ} {f : Field} {θ : Path} {u : Velocity}

theorem good_set {A : Set Point} {e : Field} {V : ℝ}
    (hw : 0 < w) (hV : 0 < V) (hA : MeasurableSet A) (ha : 2 * V ≤ volume.real A)
    (he : Measurable e) (hi : IntegrableOn (fun x => e x ^ 2) A)
    (hs : (∫ x in A, e x ^ 2) ≤ V * w ^ 2) :
    ∃ G ⊆ A, MeasurableSet G ∧ V ≤ volume.real G ∧ ∀ x ∈ G, e x ≤ w := by
  let B := A ∩ {x | w < e x}
  have hB : MeasurableSet B := hA.inter (measurableSet_lt measurable_const he)
  have hBA : B ⊆ A := inter_subset_left
  have hfin : volume A ≠ ⊤ := by
    intro h
    rw [measureReal_def, h, ENNReal.toReal_top] at ha
    linarith
  have hsmall : volume.real B ≤ V := by
    apply le_of_mul_le_mul_right _ (show 0 < w^2 by positivity)
    calc
      _ = ∫ _x in B, w^2 := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x in B, e x ^ 2 :=
        setIntegral_mono_on (integrableOn_const (measure_ne_top_of_subset hBA hfin))
          (hi.mono_set hBA) hB (fun x hx => pow_le_pow_left₀ hw.le (le_of_lt hx.2) 2)
      _ ≤ ∫ x in A, e x ^ 2 := setIntegral_mono_set hi
        (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ hx => hBA hx)
      _ ≤ _ := hs
  refine ⟨A \ B, sdiff_subset, hA.diff hB, ?_, ?_⟩
  · rw [measureReal_sdiff hBA hB hfin]
    linarith
  exact fun x hx => le_of_not_gt fun h => hx.2 ⟨hx.1, h⟩

theorem good_annulus {D : Point →L[ℝ] E} {e : Field} {r : ℝ}
    (hδ : 0 < δ) (hr : 0 < r) (he : δ * ‖D‖ = w)
    (hc : Continuous e)
    (hs : (∫ x in closedBall (0 : Point) (4 * δ), e x ^ 2) ≤ 2 * δ^2 * r^2) :
    ∃ G : Set Point, MeasurableSet G ∧ 2 * δ^2 ≤ volume.real G ∧
      ∀ x ∈ G, ‖x‖ ≤ 4 * δ ∧ 2 * w ≤ ‖D x‖ ∧ ‖D x‖ ≤ 4 * w ∧ e x ≤ r := by
  obtain ⟨p,hp⟩ := linear_box hδ he
  have hsub : box p δ ⊆ closedBall 0 (4 * δ) := fun x hx => by
    simpa [mem_closedBall] using (hp x hx).1
  have hi : IntegrableOn (fun x => e x ^ 2) (closedBall (0 : Point) (4 * δ)) :=
    (hc.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have harea : 2 * (2 * δ^2) ≤ volume.real (box p δ) := by rw [box_area p hδ]; linarith
  obtain ⟨G,hG,hGm,hm,he'⟩ := good_set hr (by positivity) (box_measurable _ _) harea
    hc.measurable (hi.mono_set hsub)
    ((setIntegral_mono_set hi (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ hx => hsub hx)).trans hs)
  refine ⟨G,hGm,hm,?_⟩
  intro x hx
  obtain ⟨hnorm,hl,hu⟩ := hp x (hG hx)
  exact ⟨hnorm,hl,hu,he' x hx⟩

theorem areaDrop_of_scalar_error {D : Point →L[ℝ] E} {g : Field}
    (hδ : 0 < δ) (ha : 0 < a) (he : δ * ‖D‖ = w)
    (hf : Continuous f) (hg : Continuous g) (hm : ∀ x, f x ≤ f 0)
    (hdrop : ∀ x, ‖x‖ ≤ 4 * δ → 2 * w ≤ ‖D x‖ → ‖D x‖ ≤ 4 * w → a / 2 ≤ g x)
    (hs : (∫ x in closedBall (0 : Point) (4 * δ), (g x - (f 0 - f x)) ^ 2)
      ≤ a^2 * δ^2 / 8) :
    AreaDrop f (a / 2) δ 2 6 := by
  have hs' := hs.trans_eq (show a^2 * δ^2 / 8 = 2 * δ^2 * (a / 4)^2 by ring)
  obtain ⟨G,hG,hm',h⟩ := good_annulus hδ (show 0 < a / 4 by positivity) he
    (hg.sub (continuous_const.sub hf)) hs'
  refine ⟨hm, G, hG, hm', ?_⟩
  intro x hx
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h x hx
  change g x - (f 0 - f x) ≤ a / 4 at h₄
  exact ⟨radius_le_six hδ h₁, by linarith [hdrop x h₁ h₂ h₃]⟩

theorem areaDrop_of_label_error {D : Point →L[ℝ] E} {P : Point → E}
    (hδ : 0 < δ) (hw : 0 < w) (he : δ * ‖D‖ = w)
    (hc : Continuous P) (hm : ∀ x, f x ≤ f 0)
    (hdrop : ∀ x, ‖x‖ ≤ 4 * δ → w ≤ ‖P x‖ → ‖P x‖ ≤ 5 * w → a / 2 ≤ f 0 - f x)
    (hs : (∫ x in closedBall (0 : Point) (4 * δ), ‖P x - D x‖ ^ 2) ≤ 2 * δ^2 * w^2) :
    AreaDrop f a δ 2 6 := by
  obtain ⟨G,hG,hm',h⟩ := good_annulus hδ hw he (hc.sub D.continuous).norm hs
  refine ⟨hm, G, hG, hm', ?_⟩
  intro x hx
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h x hx
  have hl := (norm_sub_norm_le (D x) (P x)).trans ((norm_sub_rev _ _).le.trans h₄)
  have hu := (norm_sub_norm_le (P x) (D x)).trans h₄
  exact ⟨radius_le_six hδ h₁, hdrop x h₁ (by linarith) (by linarith)⟩

open TorusFlow

theorem transported_sum_drop {ι : Type*} {q : ι → Field} {b : ι → ℝ} {m : ℝ}
    {p : Point → E} {D : Point →L[ℝ] E}
    (ha : 1 < α) (hb : α ≤ 2) (h : Solves α f S θ u) (ht : t ∈ Icc 0 S)
    (heven : ∀ x, f (-x) = f x)
    (hs : ∀ x, HasSum (fun i => b i * q i x) (f x + m))
    (hb' : ∀ i, 0 ≤ b i) (hq : ∀ i x, q i x ≤ q i 0) (j : ι)
    (hw : 0 < w) (hD : 0 < ‖D‖) (hp : Continuous p)
    (hdrop : ∀ y, w ≤ ‖p y‖ → ‖p y‖ ≤ 5 * w → 1 / 2 ≤ q j 0 - q j y)
    (herr : (∫ x in closedBall (0 : Point) (4 * (w / ‖D‖)),
      ‖p (back (of_solves h) t x) - D x‖ ^ 2) ≤ 2 * (w / ‖D‖)^2 * w^2) :
    AreaDrop (θ t) (b j) (w / ‖D‖) 2 6 := by
  have h₀ := FlowReflection.origin_value ha hb h heven ht
  have hc : ContDiff ℝ ∞ (back (of_solves h) t) :=
    (back_smooth (of_solves h) h.velocitySmooth).comp_contDiff
      ((contDiff_const (c := t)).prodMk contDiff_id) (fun _ => ⟨ht,trivial⟩)
  refine areaDrop_of_label_error (D := D) (div_pos hw hD) hw (div_mul_cancel₀ _ hD.ne')
    (hp.comp hc.continuous) ?_ ?_ herr
  · intro x
    rw [h₀, inverse_transport h ht]
    exact common_max hs hb' hq _
  intro x _ hl hu
  rw [h₀, inverse_transport h ht]
  let y := back (of_solves h) t x
  refine le_trans ?_ (common_deficit hs hb' hq j y)
  simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (hdrop y hl hu) (hb' j)

/-- The scale H = a (‖D‖ / w)^α is detected on the actual scalar
whenever the inverse-flow error is small in local L². -/
theorem transported_sum_lower {ι : Type*} {q : ι → Field} {b : ι → ℝ} {m : ℝ}
    {p : Point → E} {D : Point →L[ℝ] E}
    (ha : 1 < α) (hb : α < 2) (h : Solves α f S θ u) (ht : t ∈ Icc 0 S)
    (heven : ∀ x, f (-x) = f x)
    (hs : ∀ x, HasSum (fun i => b i * q i x) (f x + m))
    (hb' : ∀ i, 0 ≤ b i) (hq : ∀ i x, q i x ≤ q i 0) (j : ι) (hj : 0 < b j)
    (hw : 0 < w) (hD : 0 < ‖D‖) (hp : Continuous p)
    (hdrop : ∀ y, w ≤ ‖p y‖ → ‖p y‖ ≤ 5 * w → 1 / 2 ≤ q j 0 - q j y)
    (herr : (∫ x in closedBall (0 : Point) (4 * (w / ‖D‖)),
      ‖p (back (of_solves h) t x) - D x‖ ^ 2) ≤ 2 * (w / ‖D‖)^2 * w^2) :
    areaConstant α 2 6 * (b j * (‖D‖ / w) ^ α) ≤ Z α (θ t) := by
  have hd := transported_sum_drop ha hb.le h ht heven hs hb' hq j hw hD hp hdrop herr
  have hz := hd.le_Z ha hb (Lifetime.slice h ht) (by norm_num) (by norm_num) (div_pos hw hD) hj
  rwa [Real.rpow_neg (div_pos hw hD).le, ← Real.inv_rpow (div_pos hw hD).le, inv_div] at hz

end GsqgSingular.Terminal
