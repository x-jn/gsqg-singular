/- Jianuo Xu. CC BY 4.0. The induction moving spatial derivatives
   onto the right factor follows Jianuo Xu, Gsqg/StripMollify.lean,
   x-jn/gsqg-blowup, commit 5315524442723829cee65b04dccfa85617ac1f0a.
   The left input here is an arbitrary integrable function. -/
module

public import GsqgSingular.PreparedYoungTrace
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

/-!
# Plane convolution against an integrable input

The right factor is smooth and compactly supported. Uniform bounds and
integral bounds at each order come from the same differentiated kernel.
The left factor may be discontinuous on the boundary of a rectangle.
-/

noncomputable section
open MeasureTheory Set Filter Real ContinuousLinearMap
open scoped Convolution ContDiff Topology

namespace GsqgSingular.PreparedYoung

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : Field} {k : Point → E} {A C : ℝ}

def blend (f : Field) (k : Point → E) : Point → E :=
  f ⋆[lsmul ℝ ℝ, volume] k

theorem blend_def (f : Field) (k : Point → E) (x : Point) :
    blend f k x = ∫ y : Point, f y • k (x-y) := rfl

theorem blend_swap (f : Field) (k : Point → E) (x : Point) :
    blend f k x = ∫ y : Point, f (x-y) • k y := by
  rw [blend, convolution_lsmul_swap]

theorem blend_input (hi : Integrable f) (hs : HasCompactSupport k) (hk : Continuous k)
    (x : Point) : Integrable (fun y : Point => f y • k (x-y)) :=
  hs.convolutionExists_right (lsmul ℝ ℝ) hi.locallyIntegrable hk x

theorem blend_sub (hi : Integrable f) (hj : Integrable g)
    (hs : HasCompactSupport k) (hk : Continuous k) :
    blend (f-g) k = blend f k - blend g k := by
  funext x
  rw [Pi.sub_apply,blend_def,blend_def,blend_def,
    ← integral_sub (blend_input hi hs hk x) (blend_input hj hs hk x)]
  simp only [Pi.sub_apply,sub_smul]

theorem blend_smooth (hi : Integrable f) (hs : HasCompactSupport k)
    (hk : ContDiff ℝ ∞ k) : ContDiff ℝ ∞ (blend f k) :=
  hs.contDiff_convolution_right (lsmul ℝ ℝ) hi.locallyIntegrable hk

theorem blend_deriv (hi : Integrable f) (hs : HasCompactSupport k)
    (hk : ContDiff ℝ 1 k) (x : Point) :
    HasFDerivAt (blend f k) (blend f (fderiv ℝ k) x) x :=
  hs.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hi.locallyIntegrable hk x

theorem blend_order (hi : Integrable f) (n : ℕ)
    (hs : HasCompactSupport k) (hk : ContDiff ℝ ∞ k) (x : Point) :
    ‖iteratedFDeriv ℝ n (blend f k) x‖ ≤
      ∫ y, |f y| * ‖iteratedFDeriv ℝ n k (x-y)‖ := by
  induction n generalizing E with
  | zero =>
    simp only [norm_iteratedFDeriv_zero, blend_def]
    simpa only [norm_smul,Real.norm_eq_abs] using
      norm_integral_le_integral_norm (μ:=volume) (fun y => f y • k (x-y))
  | succ n ih =>
    have hd : fderiv ℝ (blend f k) = blend f (fderiv ℝ k) :=
      funext fun z => (blend_deriv hi hs (hk.of_le (by simp)) z).fderiv
    rw [← norm_iteratedFDeriv_fderiv,hd]
    simpa only [norm_iteratedFDeriv_fderiv] using
      ih (hs.fderiv ℝ) (hk.fderiv_right (by simp))

/-- A scalar majorant with both global norms controlled at scale A. -/
structure Bound (F : Field) (A : ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ F x
  uniform : ∀ x, F x ≤ A
  integrable : Integrable F
  mass : (∫ x, F x) ≤ A

variable {F H : Field}

theorem Bound.scale_nonneg (h : Bound F A) : 0 ≤ A := (h.nonneg 0).trans (h.uniform 0)

theorem Bound.mono (h : Bound F A) (hle : A ≤ C) : Bound F C :=
  ⟨h.nonneg,fun x => (h.uniform x).trans hle,h.integrable,h.mass.trans hle⟩

theorem Bound.apply (h : Bound F A) (hp : ∀ x, 0 ≤ H x) (hc : Continuous H)
    (he : ∀ x, H x ≤ F x) : Bound H A := by
  have hi := h.integrable.mono' hc.aestronglyMeasurable (Eventually.of_forall fun x =>
    (Real.norm_of_nonneg (hp x)).le.trans (he x))
  exact ⟨hp,fun x => (he x).trans (h.uniform x), hi,
    (integral_mono hi h.integrable he).trans h.mass⟩

theorem Bound.mul (h : Bound F A) (hC : 0 ≤ C) : Bound (fun x => C * F x) (C*A) :=
  ⟨fun x => mul_nonneg hC (h.nonneg x),
   fun x => mul_le_mul_of_nonneg_left (h.uniform x) hC, h.integrable.const_mul C,
   by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left h.mass hC⟩

theorem Bound.add (hf : Bound F A) (hh : Bound H C) : Bound (fun x => F x + H x) (A+C) :=
  ⟨fun x => add_nonneg (hf.nonneg x) (hh.nonneg x),
   fun x => add_le_add (hf.uniform x) (hh.uniform x), hf.integrable.add hh.integrable,
   by rw [integral_add hf.integrable hh.integrable]; exact add_le_add hf.mass hh.mass⟩

theorem bound_sum {ι : Type*} (s : Finset ι) {X : ι → Field} {a : ι → ℝ}
    (h : ∀ i ∈ s, Bound (X i) (a i)) :
    Bound (fun x => ∑ i ∈ s, X i x) (∑ i ∈ s, a i) := by
  have hi (i : ι) (hi : i ∈ s) := (h i hi).integrable
  exact ⟨fun x => Finset.sum_nonneg fun i hs => (h i hs).nonneg x,
    fun x => Finset.sum_le_sum fun i hs => (h i hs).uniform x, integrable_finsetSum s hi,
    by rw [integral_finsetSum s hi]; exact Finset.sum_le_sum fun i hs => (h i hs).mass⟩

theorem Bound.square (h : Bound F A) : Integrable (fun x => F x ^ 2) ∧
    (∫ x, F x ^ 2) ≤ A ^ 2 := by
  have hp := h.scale_nonneg
  have hb : ∀ x, F x ^ 2 ≤ A * F x := fun x => by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (h.uniform x) (h.nonneg x)
  have hi := (h.integrable.const_mul A).mono'
    (show AEStronglyMeasurable (fun x => F x ^ 2) volume from
      (h.integrable.aemeasurable.pow_const _).aestronglyMeasurable)
    (Eventually.of_forall fun x => (Real.norm_of_nonneg (sq_nonneg _)).le.trans (hb x))
  refine ⟨hi,(integral_mono hi (h.integrable.const_mul A) hb).trans ?_⟩
  rw [integral_const_mul,sq]
  exact mul_le_mul_of_nonneg_left h.mass hp

theorem blend_bound (hi : Integrable f) (h : Bound F A) (hc : Continuous F)
    (hs : HasCompactSupport F) :
    Bound (fun x => ∫ y, |f y| * F (x-y)) (A * size f) := by
  refine ⟨fun x => integral_nonneg fun y => mul_nonneg (abs_nonneg _) (h.nonneg _),?_,?_,?_⟩
  · intro x
    have hj : Integrable (fun y => |f y| * F (x-y)) := blend_input hi.abs hs hc x
    refine (integral_mono hj (hi.abs.mul_const A)
      (fun y => mul_le_mul_of_nonneg_left (h.uniform _) (abs_nonneg _))).trans_eq ?_
    rw [integral_mul_const,mul_comm]
    rfl
  · exact hi.abs.integrable_convolution (lsmul ℝ ℝ) h.integrable
  · have hu := integral_convolution (lsmul ℝ ℝ) hi.abs h.integrable
    change (∫ x, ∫ y, |f y| * F (x-y)) = size f * (∫ x, F x) at hu
    rw [hu,mul_comm]
    exact mul_le_mul_of_nonneg_right h.mass (size_nonneg _)

theorem blend_derivative_bound (hi : Integrable f) (n : ℕ)
    (hs : HasCompactSupport k) (hk : ContDiff ℝ ∞ k)
    (h : Bound (fun x => ‖iteratedFDeriv ℝ n k x‖) A) :
    Bound (fun x => ‖iteratedFDeriv ℝ n (blend f k) x‖) (A * size f) := by
  have hc := (hk.continuous_iteratedFDeriv (show (n : ℕ∞ω) ≤ ∞ by simp)).norm
  have hs' := (hs.iteratedFDeriv (𝕜:=ℝ) n).norm
  exact (blend_bound hi h hc hs').apply (fun _ => norm_nonneg _)
    ((blend_smooth hi hs hk).continuous_iteratedFDeriv (by simp)).norm
    (blend_order hi n hs hk)

theorem blend_derivative_sub (hi : Integrable f) (hj : Integrable g) (n : ℕ)
    (hs : HasCompactSupport k) (hk : ContDiff ℝ ∞ k)
    (h : Bound (fun x => ‖iteratedFDeriv ℝ n k x‖) A) :
    Bound (fun x => ‖iteratedFDeriv ℝ n (blend f k) x - iteratedFDeriv ℝ n (blend g k) x‖)
      (A * size (f-g)) := by
  have he := blend_derivative_bound (hi.sub hj) n hs hk h
  rw [blend_sub hi hj hs hk.continuous] at he
  simpa only [iteratedFDeriv_sub_apply
    ((blend_smooth hi hs hk).of_le (show (n : ℕ∞ω) ≤ ∞ by simp)).contDiffAt
    ((blend_smooth hj hs hk).of_le (show (n : ℕ∞ω) ≤ ∞ by simp)).contDiffAt] using he

end GsqgSingular.PreparedYoung
