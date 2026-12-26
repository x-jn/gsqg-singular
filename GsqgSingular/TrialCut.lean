/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialYoung

@[expose] public section

/-!
# Sharp rectangular restrictions as continuous L¹ data

The horizontal and vertical half widths remain fixed as the input
trial and the time change. The boundary is included in the rectangle.
All estimates use the ambient Lebesgue measure, including the area factor.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace GsqgSingular.TrialYoung

def rect (R r : ℝ) : Set Point :=
  Icc (-R) R ×ˢ Icc (-r) r

theorem rect_compact (R r : ℝ) : IsCompact (rect R r) := isCompact_Icc.prod isCompact_Icc

instance rectSpace (R r : ℝ) : CompactSpace (rect R r) :=
  isCompact_iff_compactSpace.mp (rect_compact R r)

variable {R r A : ℝ} {f g : Field}

theorem rect_area (hR : 0 ≤ R) (hr : 0 ≤ r) :
    volume.real (rect R r) = 4*R*r := by
  rw [rect, Measure.volume_eq_prod, measureReal_prod_prod,
    Real.volume_real_Icc_of_le (neg_le_self hR), Real.volume_real_Icc_of_le (neg_le_self hr)]
  ring

theorem rect_mem (x : Point) :
    x ∈ rect R r ↔ |x.1| ≤ R ∧ |x.2| ≤ r := by
  simp only [rect,mem_prod,mem_Icc,abs_le]

def restrict (R r : ℝ) (f : Field) : Field := (rect R r).indicator f

theorem restrict_even (R r : ℝ) (h : ∀ x, f (-x) = f x) (x : Point) :
    restrict R r f (-x) = restrict R r f x := by
  have he : (-x) ∈ rect R r ↔ x ∈ rect R r := by simp [rect_mem]
  by_cases hx : x ∈ rect R r
  · rw [restrict,indicator_of_mem (he.mpr hx),indicator_of_mem hx,h]
  rw [restrict,indicator_of_notMem (mt he.mp hx),indicator_of_notMem hx]


theorem restrict_integrable (R r : ℝ) (h : Continuous f) : Integrable (restrict R r f) := by
  have hs := rect_compact R r
  exact (h.continuousOn.integrableOn_compact hs).integrable_indicator hs.measurableSet

theorem restrict_mass (hR : 0 ≤ R) (hr : 0 ≤ r) (h : Continuous f)
    (ha : ∀ x ∈ rect R r, |f x| ≤ A) : (∫ x, |restrict R r f x|) ≤ 4*R*r*A := by
  have hs := rect_compact R r
  have he : (fun x => |restrict R r f x|) = (rect R r).indicator fun x => |f x| := by
    funext x
    by_cases hx : x ∈ rect R r <;> simp [restrict,hx]
  rw [he,integral_indicator hs.measurableSet]
  apply le_trans (setIntegral_mono_on (h.abs.continuousOn.integrableOn_compact hs)
    (continuousOn_const.integrableOn_compact hs) hs.measurableSet ha)
  rw [setIntegral_const,rect_area hR hr,smul_eq_mul]

theorem restrict_sub (R r : ℝ) (f g : Field) (x : Point) :
    restrict R r f x - restrict R r g x = restrict R r (f-g) x := by
  by_cases hx : x ∈ rect R r <;> simp [restrict,hx]


theorem restrict_eq (h : ∀ x, f x ≠ 0 → x ∈ rect R r) : restrict R r f = f := by
  funext x
  by_cases hx : x ∈ rect R r
  · exact indicator_of_mem hx _
  rw [restrict, indicator_of_notMem hx]
  exact (not_ne_iff.mp (mt (h x) hx)).symm

variable {X : Type*} [TopologicalSpace X] {T : ℝ}

def rawMap (R r : ℝ) {F : X → Field}
    (hc : Continuous (Function.uncurry F)) : C(X,C(rect R r, ℝ)) :=
  (⟨fun p : X × rect R r => F p.1 p.2,
    hc.comp (continuous_fst.prodMk continuous_snd.subtypeVal)⟩ :
    C(X × rect R r,ℝ)).curry


theorem oscillation {F : X → Field} (hR : 0 ≤ R) (hr : 0 ≤ r)
    (hc : Continuous (Function.uncurry F)) (u v : X) :
    (∫ x, |restrict R r (F u) x - restrict R r (F v) x|) ≤
      4*R*r*dist (rawMap R r hc u) (rawMap R r hc v) := by
  have hf : ∀ a, Continuous (F a) :=
    fun a => hc.comp ((continuous_const (y := a)).prodMk continuous_id)
  simp_rw [restrict_sub]
  apply restrict_mass hR hr ((hf _).sub (hf _))
  intro x hx
  change |F u x - F v x| ≤ _
  rw [← Real.dist_eq]
  exact (ContinuousMap.dist_le (f := rawMap R r hc u) (g := rawMap R r hc v)
    dist_nonneg).mp le_rfl (⟨x,hx⟩ : rect R r)


/-- Uniform-in-time L¹ continuity with no regularity of the hard cutoff. -/
theorem restriction_continuous {F : X × Icc (0:ℝ) T → Field}
    (hR : 0 ≤ R) (hr : 0 ≤ r) (hc : Continuous (Function.uncurry F))
    (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ t : Icc (0:ℝ) T,
      (∫ z, |restrict R r (F (y,t)) z - restrict R r (F (x,t)) z|) < ε := by
  let H := (rawMap R r hc).curry
  have h : ContinuousAt (fun y => 4*R*r*dist (H y) (H x)) x :=
    (continuous_const.mul (H.continuous.dist continuous_const)).continuousAt
  filter_upwards [h.eventually (gt_mem_nhds
    (show 4*R*r*dist (H x) (H x) < ε by simpa using hε))] with y hy
  intro t
  apply lt_of_le_of_lt _ hy
  apply le_trans (oscillation hR hr hc (y,t) (x,t))
  exact mul_le_mul_of_nonneg_left
    ((ContinuousMap.dist_le (f := H y) (g := H x) dist_nonneg).mp le_rfl t)
    (by positivity)


theorem time_continuous {F : X → Field}
    (hR : 0 ≤ R) (hr : 0 ≤ r) (hc : Continuous (Function.uncurry F))
    (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, (∫ z, |restrict R r (F y) z - restrict R r (F x) z|) < ε := by
  let H := rawMap R r hc
  have h : ContinuousAt (fun y => 4*R*r*dist (H y) (H x)) x :=
    (continuous_const.mul (H.continuous.dist continuous_const)).continuousAt
  filter_upwards [h.eventually (gt_mem_nhds
    (show 4*R*r*dist (H x) (H x) < ε by simpa using hε))] with y hy
  exact lt_of_le_of_lt (oscillation hR hr hc y x) hy

end GsqgSingular.TrialYoung
