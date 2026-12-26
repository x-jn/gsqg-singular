/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileUniform
public import GsqgSingular.FirstProfileContinuous
public import GsqgSingular.GraphLevelResponseSpatial
public import GsqgSingular.GraphLevelResponseSymmetry

@[expose] public section

/-!
# From strip Fourier coefficients to the graph estimates

For each argument of the physical reconstruction, use the same
closed-interval time translation. The estimates also cover the
endpoint derivatives and variation of the input.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set Filter MeasureTheory GraphLevel GraphLevel.ErrorMode
open GraphLevel.ErrorMode.Time (J shifted shift_mem Follows OddAt)
open Horizontal Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ContDiff Topology

variable {T e s f : ℝ} {p : ℝ → ℝ} {m n : ℕ} {μ : Measure ℝ} {W : Weights (J T)}
  {u : Strip W μ e m} {v : Strip W μ e n}

def restored (h : 0 ≤ T) (u : Strip W μ e m) := shifted T (Time.column h u 0)

theorem restored_eq (h : 0 ≤ T) (u : Strip W μ e m) (t x y : ℝ) :
    restored h u ((t-T,x),y) = Time.column h u 0 ((t,x),y) := by
  simp [restored,shifted,Time.event]

theorem restored_bound (h : 0 ≤ T) (hw : ∀ t, W.w t ≤ 1)
    (u : Strip W μ e m) (hs : s ∈ Icc (-T) 0) (x y : ℝ) :
    |restored h u ((s,x),y)| ≤ ‖u‖ := by
  let t : J T := ⟨s+T,shift_mem hs⟩
  rw [← Real.norm_eq_abs]
  exact (Time.column_bound h u t 0 x y).trans (mul_le_of_le_one_left (norm_nonneg _) (hw t))

theorem restored_fifth (h : 0 ≤ T) (he : 0 < e) (he' : e ≤ 1/10)
    (hω : ∀ t, W.ω t = f) (hw : ∀ t, W.w t ≤ 1)
    (hm : 5 ≤ m) (hu : ‖u‖ ≤ 1) :
    Fifth e T f (2^m) (restored h u) := by
  intro s hs
  let t : J T := ⟨s+T,shift_mem hs⟩
  have H := Time.shifted_bound h he he' u hs
  rw [hω] at H
  refine ⟨H.reg.of_le (by exact_mod_cast hm),fun k hk x hx =>
    (H.bound k (hk.trans hm) x hx).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_of_le_one_right (by positivity)
    ((mul_le_of_le_one_left (norm_nonneg _) (hw t)).trans hu)

theorem restored_vertical (h : 0 ≤ T) (hw : ∀ t, W.w t ≤ 1)
    (hm : 0 < m) (A : Admissible e (Icc (-T) 0) p (restored h u))
    (hs : s ∈ Icc (-T) 0) (x : ℝ) {y : ℝ} (hy : y ∈ bands e) :
    ‖fderivWithin ℝ (restored h u) (shape (Icc (-T) 0) (bands e)) ((s,x),y) ((0,0),1)‖
      ≤ ‖u‖ := by
  let t : J T := ⟨s+T,shift_mem hs⟩
  have H := (A.smooth.differentiableOn one_ne_zero ((s,x),y) ⟨⟨hs,trivial⟩,hy⟩).hasFDerivWithinAt
  have h' : HasDerivWithinAt (fun r => restored h u ((s,x),r))
      (fderivWithin ℝ (restored h u) (shape (Icc (-T) 0) (bands e)) ((s,x),y) ((0,0),1))
      (bands e) y :=
    H.comp_hasDerivWithinAt (t := shape (Icc (-T) 0) (bands e)) y
      (((hasDerivAt_const y (s,x)).prodMk (hasDerivAt_id' y)).hasDerivWithinAt)
      (fun _ hr => ⟨⟨hs,trivial⟩,hr⟩)
  have H' : HasDerivWithinAt (fun r => restored h u ((s,x),r))
      (Time.column h u 1 ((t,x),y)) (bands e) y := by
    rw [bands_eq_domain]
    exact Time.column_vertical h A.positive A.narrow hm u t x y
      (by rwa [← bands_eq_domain])
  have hy' := unique_bands A.positive y hy
  rw [← h'.derivWithin hy',H'.derivWithin hy']
  exact (Time.column_bound h u t 1 x y).trans (mul_le_of_le_one_left (norm_nonneg _) (hw t))

theorem restored_time (h : 0 < T) (hw : ∀ t, W.w t ≤ 1)
    (A : Admissible e (Icc (-T) 0) p (restored h.le u)) (hv : Follows h.le u v)
    (hs : s ∈ Icc (-T) 0) (x : ℝ) {y : ℝ} (hy : y ∈ bands e) :
    ‖fderivWithin ℝ (restored h.le u) (shape (Icc (-T) 0) (bands e)) ((s,x),y) ((1,0),0)‖
      ≤ ‖v‖ := by
  let t : J T := ⟨s+T,shift_mem hs⟩
  let y' : Horizontal.VerticalJet.domain e := ⟨y,by rwa [← bands_eq_domain]⟩
  have hd : HasDerivWithinAt (fun r => r+T) 1 (Icc (-T) 0) s :=
    ((hasDerivAt_id' s).add_const T).hasDerivWithinAt
  have H : HasDerivWithinAt (fun r => restored h.le u ((r,x),y))
      (Time.column h.le v 0 ((t,x),y)) (Icc (-T) 0) s := by
    have d := (Time.column_time hv t x y').comp s hd (fun _ hr => shift_mem hr)
    rw [mul_one] at d
    exact d
  rw [graph_time (uniqueDiffOn_Icc (neg_lt_zero.mpr h)) hs hy A.smooth H]
  exact (Time.column_bound h.le v t 0 x y).trans (mul_le_of_le_one_left (norm_nonneg _) (hw t))

theorem restored_sub (h : 0 ≤ T) (hw : ∀ t, W.w t ≤ 1)
    (u u' : Strip W μ e m)
    (hs : s ∈ Icc (-T) 0) (x : ℝ) {y : ℝ} (hy : y ∈ bands e) :
    |restored h u ((s,x),y) - restored h u' ((s,x),y)| ≤ ‖u-u'‖ := by
  let t : J T := ⟨s+T,shift_mem hs⟩
  let y' : Horizontal.VerticalJet.domain e := ⟨y,by rwa [← bands_eq_domain]⟩
  have hh := Time.column_add h (u-u') u' t x y'
  rw [sub_add_cancel] at hh
  change |Time.column h u 0 ((t,x),y') - Time.column h u' 0 ((t,x),y')| ≤ _
  rw [hh,add_sub_cancel_right]
  exact restored_bound h hw (u-u') hs x y

theorem restored_uniform {X : Type*} [TopologicalSpace X]
    (h : 0 < T) (hw : ∀ t, W.w t ≤ 1)
    {U : X → Strip W μ e m} {V : X → Strip W μ e n}
    (A : ∀ i, Admissible e (Icc (-T) 0) p (restored h.le (U i)))
    (hv : ∀ i, Follows h.le (U i) (V i)) (hc : Continuous U) :
    UniformGraph e T (fun i => restored h.le (U i)) := by
  intro a ε hε
  have he : Continuous (fun b : X × Icc (0:ℝ) T =>
      ‖U b.1 - U a.1‖ + ‖V a.1‖ * |b.2.val-a.2.val|) := by fun_prop
  have ha :  ‖U a.1 - U a.1‖ + ‖V a.1‖ * |a.2.val-a.2.val| < ε := by simpa using hε
  filter_upwards [he.continuousAt.eventually (ge_mem_nhds ha)] with b hb
  intro x y hy
  refine (abs_sub_le _ (restored h.le (U a.1) ((b.2.val-T,x),y)) _).trans
    ((add_le_add (restored_sub h.le hw (U b.1) (U a.1)
      (FirstScale.first_mem b.2.property) x hy) ?_).trans hb)
  exact temporal_lip (A a.1) hy (fun _ hs => restored_time h hw (A a.1) (hv a.1) hs x hy)
    b.2.property a.2.property

theorem restored_odd [μ.IsNegInvariant] (h : 0 ≤ T)
    (ho : ∀ t, OddAt u t) (hs : s ∈ Icc (-T) 0) :
    ∀ x, ∀ y ∈ bands e, restored h u ((s,-x),-y) = -restored h u ((s,x),y) :=
  OddAt.shifted_odd h hs (ho _)

end GsqgSingular.FirstProfile
