/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileShape

@[expose] public section

/-!
# Time and vertical moduli for the disjoint level intervals

The vertical derivative bound is only imposed on the two transition
bands. Crossing the gap uses the displacement bound alone.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open GraphLevel FirstScale Set

variable {I : Set ℝ} {T t s x y w e D : ℝ} {p : ℝ → ℝ} {Z : Event → ℝ}

theorem vertical_lip (A : Admissible e I p Z) (ht : t ∈ I) (hD : 0 ≤ D)
    (hz : ∀ y ∈ bands e, |Z ((t,x),y)| ≤ D)
    (hd : ∀ y ∈ bands e,
      ‖fderivWithin ℝ Z (shape I (bands e)) ((t,x),y) ((0,0),1)‖ ≤ D)
    (hy : y ∈ bands e) (hw : w ∈ bands e) :
    |Z ((t,x),y) - Z ((t,x),w)| ≤ 2*D*|y-w| := by
  have H {J : Set ℝ} (hj : J ⊆ bands e) (hc : Convex ℝ J) (h₁ : y ∈ J) (h₂ : w ∈ J) :
      |Z ((t,x),y) - Z ((t,x),w)| ≤ 2*D*|y-w| := by
    let g := fun v => fderivWithin ℝ Z (shape I (bands e)) ((t,x),v) ((0,0),1)
    have hder (v) (hv : v ∈ J) : HasDerivWithinAt (fun q => Z ((t,x),q)) (g v) J v := by
      have H := (A.smooth.differentiableOn one_ne_zero ((t,x),v)
        ⟨⟨ht,trivial⟩,hj hv⟩).hasFDerivWithinAt
      exact H.comp_hasDerivWithinAt (t := shape I (bands e)) v
        (((hasDerivAt_const v (t,x)).prodMk (hasDerivAt_id' v)).hasDerivWithinAt)
        (fun _ hr => ⟨⟨ht,trivial⟩,hj hr⟩)
    rw [← Real.norm_eq_abs,← Real.norm_eq_abs]
    exact hc.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := g) hder
      (fun v hv => (hd v (hj hv)).trans (by linarith)) h₂ h₁
  have H' (h : 1 ≤ |y-w|) : |Z ((t,x),y) - Z ((t,x),w)| ≤ 2*D*|y-w| :=
    (abs_sub _ _).trans ((add_le_add (hz y hy) (hz w hw)).trans
      (by rw [← two_mul]; exact le_mul_of_one_le_right (by positivity) h))
  rcases hy with hy | hy <;> rcases hw with hw | hw
  · exact H subset_union_left (convex_Icc _ _) hy hw
  · exact H' (le_trans (by linarith [show 1-e ≤ y from hy.1,show w ≤ -1+e from hw.2,
      A.narrow]) (le_abs_self _))
  · exact H' (le_trans (by linarith [show y ≤ -1+e from hy.2,show 1-e ≤ w from hw.1,
      A.narrow]) (neg_le_abs _))
  · exact H subset_union_right (convex_Icc _ _) hy hw

theorem vertical_half (A : Admissible e I p Z) (ht : t ∈ I) (x : ℝ)
    (y : ℝ) (hy : y ∈ bands e) (w : ℝ) (hw : w ∈ bands e) :
    |Z ((t,x),y) - Z ((t,x),w)| ≤ 1/2 * |y-w| :=
  (vertical_lip (x := x) A ht (by norm_num : (0:ℝ) ≤ 1/16)
    (fun _ h => A.small _ ⟨⟨ht,trivial⟩,h⟩)
    (fun _ h => A.slope _ ⟨⟨ht,trivial⟩,h⟩) hy hw).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))

theorem temporal_lip (A : Admissible e (Icc (-T) 0) p Z) (hy : y ∈ bands e)
    (hd : ∀ q ∈ Icc (-T) 0,
      ‖fderivWithin ℝ Z (shape (Icc (-T) 0) (bands e)) ((q,x),y) ((1,0),0)‖ ≤ D)
    (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    |Z ((t-T,x),y) - Z ((s-T,x),y)| ≤ D*|t-s| := by
  let J := Icc (-T) 0
  let g := fun q => fderivWithin ℝ Z (shape J (bands e)) ((q,x),y) ((1,0),0)
  have hder (q) (hq : q ∈ J) : HasDerivWithinAt (fun u => Z ((u,x),y)) (g q) J q := by
    have H := (A.smooth.differentiableOn one_ne_zero ((q,x),y)
      ⟨⟨hq,trivial⟩,hy⟩).hasFDerivWithinAt
    exact H.comp_hasDerivWithinAt (t := shape J (bands e)) q
      ((((hasDerivAt_id' q).prodMk (hasDerivAt_const q x)).prodMk
        (hasDerivAt_const q y)).hasDerivWithinAt) (fun _ h => ⟨⟨h,trivial⟩,hy⟩)
  simpa only [Real.norm_eq_abs,sub_sub_sub_cancel_right] using
    (convex_Icc (-T) 0).norm_image_sub_le_of_norm_hasDerivWithin_le (f' := g)
      hder hd (first_mem hs) (first_mem ht)

end GsqgSingular.FirstProfile
