/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelResponseSpatial

@[expose] public section

/-!
# Pointwise bounds along the first strip

The weighted norm of the complete graph controls its value and the
vertical slope. The weighted norm of its time derivative controls its
time variation. No projection is used on input frequencies.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace GsqgSingular.GraphLevel.ErrorMode.Time
open Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)

variable {S ε : ℝ} {μ : Measure ℝ} {W : Weights (J S)} {m n : ℕ}
    {u : Strip W μ ε m} {v : Strip W μ ε n}

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 950000

theorem shifted_point (h : 0 ≤ S) (u : Strip W μ ε m)
    (t : J S) (x y : ℝ) :
    shifted S (column h u 0) ((t.val-S,x),y) = column h u 0 ((t,x),y) := by
  simp only [shifted,Function.comp_apply,event,sub_add_cancel]

theorem Follows.shifted_temporal (hS : 0 < S) (he : 0 < ε)
    (he' : ε ≤ 1/10) (hm : 0 < m) (hf : Follows hS.le u v)
    {s : ℝ} (hs : s ∈ Icc (-S) 0) (x : ℝ) {y : ℝ} (hy : y ∈ bands ε) :
    let Z := shifted S (column hS.le u 0)
    let I := Icc (-S) 0
    ‖fderivWithin ℝ Z (shape I (bands ε)) ((s,x),y) ((1,0),0)‖ ≤
      W.w ⟨s+S,shift_mem hs⟩ * ‖v‖ := by
  intro Z I
  let t : J S := ⟨s+S,shift_mem hs⟩
  have hz := shifted_regular (joint (u := u) (v := v) hS he he' hm hf)
  have hd := (hz.differentiableOn one_ne_zero ((s,x),y) ⟨⟨hs,trivial⟩,hy⟩).hasFDerivWithinAt
  have h₁ : HasDerivWithinAt (fun r => Z ((r,x),y))
      (fderivWithin ℝ Z (shape I (bands ε)) ((s,x),y) ((1,0),0)) I s :=
    hd.comp_hasDerivWithinAt (l := Z) (f := fun r : ℝ => ((r,x),y)) (t := shape I (bands ε)) s
      ((((hasDerivAt_id' s).prodMk (hasDerivAt_const s x)).prodMk
        (hasDerivAt_const s y)).hasDerivWithinAt)
      (fun _ h => ⟨⟨h,trivial⟩,hy⟩)
  have ht : HasDerivWithinAt (fun r => r+S) 1 I s :=
    ((hasDerivAt_id' s).add_const S).hasDerivWithinAt
  have h₂ : HasDerivWithinAt (fun r => Z ((r,x),y)) (column hS.le v 0 ((t,x),y)) I s := by
    have h := (column_time (u := u) (v := v) hf t x ⟨y,bands_eq_domain ε ▸ hy⟩).comp
      s ht (fun _ h => shift_mem h)
    rw [mul_one] at h
    exact h
  have hu : UniqueDiffWithinAt ℝ I s := uniqueDiffOn_Icc (neg_lt_zero.mpr hS) s hs
  rw [← h₁.derivWithin hu,h₂.derivWithin hu]
  exact column_bound hS.le v t _ _ _

theorem Follows.shifted_vertical (hS : 0 < S) (he : 0 < ε)
    (he' : ε ≤ 1/10) (hm : 0 < m) (hf : Follows hS.le u v)
    (t : J S) (x : ℝ) {y : ℝ} (hy : y ∈ bands ε) :
    let Z := shifted S (column hS.le u 0)
    let I := Icc (-S) 0
    ‖fderivWithin ℝ Z (shape I (bands ε)) ((t.val-S,x),y) ((0,0),1)‖ ≤
      W.w t * ‖u‖ := by
  intro Z I
  have hz := shifted_regular (joint (u := u) (v := v) hS he he' hm hf)
  have ht : t.val-S ∈ I := ⟨by linarith [t.property.1],by linarith [t.property.2]⟩
  have hd := (hz.differentiableOn one_ne_zero ((t.val-S,x),y) ⟨⟨ht,trivial⟩,hy⟩).hasFDerivWithinAt
  have h₁ : HasDerivWithinAt (fun r => Z ((t.val-S,x),r))
      (fderivWithin ℝ Z (shape I (bands ε)) ((t.val-S,x),y) ((0,0),1)) (bands ε) y :=
    hd.comp_hasDerivWithinAt (l := Z) (f := fun r : ℝ => ((t.val-S,x),r)) (t := shape I (bands ε)) y
      (((hasDerivAt_const y ((t.val-S,x) : Point)).prodMk (hasDerivAt_id' y)).hasDerivWithinAt)
      (fun _ h => ⟨⟨ht,trivial⟩,h⟩)
  have h₂ : HasDerivWithinAt (fun r => Z ((t.val-S,x),r))
      (column hS.le u 1 ((t,x),y)) (bands ε) y := by
    simp only [Z,shifted_point,bands_eq_domain]
    exact column_vertical hS.le he he' hm u t x y (bands_eq_domain ε ▸ hy)
  have hu := unique_bands he _ hy
  rw [← h₁.derivWithin hu,h₂.derivWithin hu]
  exact column_bound hS.le u t _ _ _

end GsqgSingular.GraphLevel.ErrorMode.Time
