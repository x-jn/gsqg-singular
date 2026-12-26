/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowReverse
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Calculus.Deriv.AffineMap

@[expose] public section

/-!
# Selection on line segments

Two lifted positions are allowed to cross many wavelengths. The same
matrix bound applies to the derivative at a point and to the averaged
derivative on the full chord, including a chord of zero length.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real MeasureTheory Filter MovingFrame TorusFlow
variable {S : Set Point} {p q : Point} {f : Point → Point}

def chord (f : Point → Point) (p q : Point) (r : ℝ) : Mat :=
  fderiv ℝ f (AffineMap.lineMap q p r)

def average (f : Point → Point) (p q : Point) : Mat :=
  ∫ r in Ioc (0:ℝ) 1, chord f p q r

theorem chord_cont (hS : Convex ℝ S) (hp : p ∈ S) (hq : q ∈ S)
    (hc : ContinuousOn (fderiv ℝ f) S) :
    ContinuousOn (chord f p q) (Icc 0 1) :=
  hc.comp (AffineMap.lineMap q p : ℝ →ᵃ[ℝ] Point).differentiable.continuous.continuousOn
    (hS.mapsTo_lineMap hq hp)

theorem chord_integrable (hS : Convex ℝ S) (hp : p ∈ S) (hq : q ∈ S)
    (hc : ContinuousOn (fderiv ℝ f) S) :
    IntegrableOn (chord f p q) (Ioc 0 1) :=
  ((chord_cont hS hp hq hc).integrableOn_Icc).mono_set Ioc_subset_Icc_self

theorem average_apply (hS : Convex ℝ S) (hp : p ∈ S) (hq : q ∈ S)
    (hc : ContinuousOn (fderiv ℝ f) S) (hd : ∀ x ∈ S, DifferentiableAt ℝ f x) :
    average f p q (p-q) = f p - f q := by
  rw [average,ContinuousLinearMap.integral_apply (chord_integrable hS hp hq hc),
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  have h (r : ℝ) (hr : r ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun s : ℝ => f (AffineMap.lineMap q p s)) (chord f p q r (p-q)) r := by
    rw [uIcc_of_le zero_le_one] at hr
    exact (hd _ (hS.lineMap_mem hq hp hr)).hasFDerivAt.comp_hasDerivAt r
      AffineMap.hasDerivAt_lineMap
  have hi := ((chord_cont hS hp hq hc).clm_apply (continuousOn_const (c := p-q))).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h hi]
  simp

def hull (D : Set Mat) : Set Mat := closure (convexHull ℝ D)

theorem mem_hull {D : Set Mat} {A : Mat} (h : A ∈ D) : A ∈ hull D :=
  subset_closure (subset_convexHull ℝ D h)

theorem hull_subset {D V : Set Mat} (hcv : Convex ℝ V) (hcl : IsClosed V) (h : D ⊆ V) :
    hull D ⊆ V := closure_minimal (convexHull_min h hcv) hcl

theorem average_mem {D : Set Mat} (hS : Convex ℝ S) (hp : p ∈ S) (hq : q ∈ S)
    (hc : ContinuousOn (fderiv ℝ f) S) (hd : ∀ x ∈ S, fderiv ℝ f x ∈ D) :
    average f p q ∈ hull D := by
  let : IsProbabilityMeasure (volume.restrict (Ioc (0:ℝ) 1)) := by
    constructor
    simp [Measure.restrict_apply,Real.volume_Ioc]
  refine (convex_convexHull ℝ D).closure.integral_mem isClosed_closure ?_
    (chord_integrable hS hp hq hc)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact mem_hull (hd _ (hS.lineMap_mem hq hp (Ioc_subset_Icc_self hr)))

variable {a b K : ℝ} {U V : Velocity} {X Y : ℝ → Point} {P : ℝ → Set Point}

def samples (U V : Velocity) (P : ℝ → Set Point) (t : ℝ) : Set Mat :=
  fderiv ℝ (U t) '' P t ∪ fderiv ℝ (V t) '' P t

def meanPath (U : Velocity) (X Y : ℝ → Point) (t : ℝ) : Mat :=
  average (U t) (X t) (Y t)

theorem meanPath_mem (V : Velocity) (hP : ∀ t ∈ Icc a b, Convex ℝ (P t))
    (hx : ∀ t ∈ Icc a b, X t ∈ P t) (hy : ∀ t ∈ Icc a b, Y t ∈ P t)
    (hc : ∀ t ∈ Icc a b, ContinuousOn (fderiv ℝ (U t)) (P t)) :
    ∀ t ∈ Icc a b, meanPath U X Y t ∈ hull (samples U V P t) := by
  intro t ht
  exact average_mem (hP t ht) (hx _ ht) (hy _ ht) (hc _ ht) fun _ h =>
    Or.inl (mem_image_of_mem _ h)

/-- Exact variational equation for the difference. -/
theorem difference_path (hP : ∀ t ∈ Icc a b, Convex ℝ (P t))
    (hx : ∀ t ∈ Icc a b, X t ∈ P t) (hy : ∀ t ∈ Icc a b, Y t ∈ P t)
    (hc : ∀ t ∈ Icc a b, ContinuousOn (fderiv ℝ (U t)) (P t))
    (hd : ∀ t ∈ Icc a b, ∀ p ∈ P t, DifferentiableAt ℝ (U t) p)
    (ax : AbsolutelyContinuousOnInterval X a b) (ay : AbsolutelyContinuousOnInterval Y a b)
    (dx : ∀ᵐ t, t ∈ Icc a b → HasDerivAt X (U t (X t)) t)
    (dy : ∀ᵐ t, t ∈ Icc a b → HasDerivAt Y (U t (Y t)) t) :
    LinearPath (meanPath U X Y) a b (X-Y) := by
  refine ⟨ax.sub ay,?_⟩
  filter_upwards [dx,dy] with t hx' hy' ht
  exact ((hx' ht).sub (hy' ht)).congr_deriv
    (average_apply (hP _ ht) (hx _ ht) (hy _ ht) (hc _ ht) (hd _ ht)).symm

/-- A selection constrained almost everywhere. Measurability is only needed to construct a solution. -/
def Selected (D : ℝ → Set Mat) (a b : ℝ) (A : ℝ → Mat) : Prop :=
  ∀ᵐ r, r ∈ Icc a b → A r ∈ hull (D r)

def CommonGrowth (D : ℝ → Set Mat) (g : ℝ → ℝ) (a b K : ℝ) : Prop :=
  ∀ A, Selected D a b A → Growth A g a b K

theorem CommonGrowth.difference {g : ℝ → ℝ} (h : CommonGrowth (samples U V P) g a b K)
    (hab : a ≤ b) (hP : ∀ t ∈ Icc a b, Convex ℝ (P t))
    (hx : ∀ t ∈ Icc a b, X t ∈ P t) (hy : ∀ t ∈ Icc a b, Y t ∈ P t)
    (hc : ∀ t ∈ Icc a b, ContinuousOn (fderiv ℝ (U t)) (P t))
    (hd : ∀ t ∈ Icc a b, ∀ p ∈ P t, DifferentiableAt ℝ (U t) p)
    (ax : AbsolutelyContinuousOnInterval X a b) (ay : AbsolutelyContinuousOnInterval Y a b)
    (dx : ∀ᵐ t, t ∈ Icc a b → HasDerivAt X (U t (X t)) t)
    (dy : ∀ᵐ t, t ∈ Icc a b → HasDerivAt Y (U t (Y t)) t) :
    normE (X b-Y b) * g a ≤ K * g b * normE (X a-Y a) := by
  have hm : Selected (samples U V P) a b (meanPath U X Y) :=
    Filter.Eventually.of_forall (meanPath_mem V hP hx hy hc)
  have hdif := difference_path hP hx hy hc hd ax ay dx dy
  have he := h (meanPath U X Y) hm (u := a) (v := b) le_rfl hab le_rfl hdif
  simpa only [Pi.sub_apply] using he

end GsqgSingular.OldFlow
end
