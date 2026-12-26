/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.LocalSeries

@[expose] public section

/-!
# Distinct time weights for the two-increment estimate

Integration on two line segments keeps one time multiplier attached to
the increment and the other attached to its difference. The small ball
in the hypotheses is the original unweighted ball. No upper or lower
bound on those multipliers occurs in the estimate.
-/

noncomputable section
set_option maxHeartbeats 720000
open Set Metric
namespace GsqgSingular.Horizontal.Series

variable {T X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {m : ℕ} {A B r : ℝ}
    {p : FormalMultilinearSeries ℂ X X} {x u v : X}

private theorem interval_norm {s : ℂ} (hs : s ∈ segment ℝ (0 : ℂ) 1) :
    ‖s‖ ≤ 1 ∧ ‖1-s‖ ≤ 1 := by
  have h₀ : segment ℝ (0 : ℂ) 1 ⊆ closedBall 0 1 :=
    (convex_closedBall _ _).segment_subset (by simp) (by simp)
  have h₁ : segment ℝ (0 : ℂ) 1 ⊆ closedBall 1 1 :=
    (convex_closedBall _ _).segment_subset (by simp) (by simp)
  exact ⟨by simpa using h₀ hs, by simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using h₁ hs⟩

private theorem interval_bound {f g : ℂ → X} {C : ℝ}
    (hd : ∀ s ∈ segment ℝ (0 : ℂ) 1, HasDerivAt f (g s) s)
    (hb : ∀ s ∈ segment ℝ (0 : ℂ) 1, ‖g s‖ ≤ C) : ‖f 1 - f 0‖ ≤ C := by
  simpa using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hd s hs).hasDerivWithinAt) hb (convex_segment _ _)
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)

private theorem line_norm (u v : X) {s : ℂ} (hs : s ∈ segment ℝ (0 : ℂ) 1) :
    ‖v + s • (u-v)‖ ≤ ‖u‖ + ‖v‖ := by
  have he : v + s • (u-v) = s • u + (1-s) • v := by
    rw [smul_sub, sub_smul, one_smul]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (interval_norm hs).1)
    (mul_le_of_le_one_left (norm_nonneg _) (interval_norm hs).2)

namespace Observations
variable [CompleteSpace X] {O : Observations T X Y}
    {M N : X →L[ℂ] X} {σ τ : T → ℂ}

/-- The full series retains a prescribed multiplier on its difference,
including at the level of the first variation. -/
theorem Local.weighted_lipschitz (h : O.Local p A) (hp : Bound p m B A)
    (hm : O.Scalar M σ) (hr : A*r < 1) (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    ‖M (p.sum u - p.sum v)‖ ≤ majorant (m+1) (B * 2^m * A) A r * ‖M (u-v)‖ := by
  let : NormedSpace ℝ X := .restrictScalars ℝ ℂ X
  let a := fun s : ℂ => v + s • (u-v)
  let f := fun s => M (p.sum (a s))
  let g := fun s => p.derivSeries.sum (a s) (M (u-v))
  have ha (s : ℂ) (hs : s ∈ segment ℝ (0 : ℂ) 1) : ‖a s‖ ≤ r := by
    have he : a s ∈ segment ℝ v u := by
      obtain ⟨d,b,hd,hb,hdb,rfl⟩ := hs
      refine ⟨d,b,hd,hb,hdb,?_⟩
      unfold a
      rw [smul_zero,zero_add,smul_assoc,one_smul,smul_sub,
        show d = 1-b by linarith,sub_smul,one_smul]
      abel
    simpa using (convex_closedBall (0:X) r).segment_subset
      (by simpa using hv : v ∈ closedBall (0:X) r)
      (by simpa using hu : u ∈ closedBall (0:X) r) he
  have hd (s : ℂ) (hs : s ∈ segment ℝ (0 : ℂ) 1) : HasDerivAt f (g s) s := by
    have hr' := (mul_le_mul_of_nonneg_left (ha s hs) hp.A_nonneg).trans_lt hr
    have h₁ := FormalMultilinearSeries.hasFDerivAt_sum (hp.in_radius hr')
    unfold g
    rw [← h.first_scalar hp hm hr']
    exact M.hasFDerivAt.comp_hasDerivAt s (h₁.comp_hasDerivAt s (line_deriv v _ s))
  have hb (s : ℂ) (hs : s ∈ segment ℝ (0 : ℂ) 1) :
      ‖g s‖ ≤ majorant (m+1) (B * 2^m * A) A r * ‖M (u-v)‖ :=
    ((p.derivSeries.sum (a s)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hp.deriv.sum_le hr (ha s hs)) (norm_nonneg _))
  simpa only [f, a, zero_smul, one_smul, add_zero, show v + (u-v) = u by abel, map_sub] using
    interval_bound hd hb

theorem Local.weighted_derivative (h : O.Local p A) (hp : Bound p m B A)
    (hm : O.Scalar M σ) (hr : A*r < 1) (hx : ‖x‖ + ‖u‖ ≤ r) (z : X) :
    ‖M (p.derivSeries.sum (x+u) z - p.derivSeries.sum x z)‖ ≤
      constant m B A r * ‖M u‖ * ‖z‖ := by
  let a := fun s : ℂ => x + s • u
  let f := fun s => M (p.derivSeries.sum (a s) z)
  let g := fun s => p.derivSeries.derivSeries.sum (a s) (M u) z
  have ha (s : ℂ) (hs : s ∈ segment ℝ (0 : ℂ) 1) : ‖a s‖ ≤ r := by
    refine (norm_add_le _ _).trans ((add_le_add le_rfl ?_).trans hx)
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (interval_norm hs).1
  have hd (s : ℂ) (hs : s ∈ segment ℝ (0 : ℂ) 1) : HasDerivAt f (g s) s := by
    have hr' := (mul_le_mul_of_nonneg_left (ha s hs) hp.A_nonneg).trans_lt hr
    have hf : HasDerivAt (fun t => p.derivSeries.sum (a t) z)
        (p.derivSeries.derivSeries.sum (a s) u z) s := by
      have h₁ := FormalMultilinearSeries.hasFDerivAt_sum (hp.deriv.in_radius hr')
      simpa only [Function.comp_apply, map_zero, add_zero] using
        (h₁.comp_hasDerivAt s (line_deriv x u s)).clm_apply (hasDerivAt_const s z)
    unfold g
    rw [← h.second_scalar hp hm hr']
    exact M.hasFDerivAt.comp_hasDerivAt s hf
  have hb (s : ℂ) (hs : s ∈ segment ℝ (0 : ℂ) 1) :
      ‖g s‖ ≤ constant m B A r * ‖M u‖ * ‖z‖ := by
    refine ((p.derivSeries.derivSeries.sum (a s) (M u)).le_opNorm z).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact ((p.derivSeries.derivSeries.sum (a s)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hp.deriv.deriv.sum_le hr (ha s hs)) (norm_nonneg _))
  simpa only [f, a, zero_smul, one_smul, add_zero, map_sub] using interval_bound hd hb

theorem Local.weighted_remainder (h : O.Local p A) (hp : Bound p m B A)
    (hm : O.Scalar M σ) (hn : O.Scalar N τ)
    (hr : A*r < 1) (hx : ‖x‖ + (‖u‖ + ‖v‖) ≤ r) :
    ‖M (N (p.sum (x+u) - p.sum (x+v) - fderiv ℂ p.sum x (u-v)))‖ ≤
      constant m B A r * (‖M u‖ + ‖M v‖) * ‖N (u-v)‖ := by
  let a := fun s : ℂ => v + s • (u-v)
  let f := fun s : ℂ => M (N (p.sum (x + a s) - s • p.derivSeries.sum x (u-v)))
  let g := fun s : ℂ => M (p.derivSeries.sum (x + a s) (N (u-v)) -
    p.derivSeries.sum x (N (u-v)))
  have h₀ : ‖x‖ ≤ r := (le_add_of_nonneg_right (by positivity)).trans hx
  have hx' := (mul_le_mul_of_nonneg_left h₀ hp.A_nonneg).trans_lt hr
  have ha (s : ℂ) (hs : s ∈ segment ℝ (0 : ℂ) 1) : ‖x‖ + ‖a s‖ ≤ r :=
    (add_le_add le_rfl (line_norm u v hs)).trans hx
  have hd (s : ℂ) (hs : s ∈ segment ℝ (0 : ℂ) 1) : HasDerivAt f (g s) s := by
    have hr' := (mul_le_mul_of_nonneg_left ((norm_add_le x _).trans (ha s hs))
      hp.A_nonneg).trans_lt hr
    have h₁ := FormalMultilinearSeries.hasFDerivAt_sum (hp.in_radius hr')
    have h₂ : HasDerivAt (fun t : ℂ => x + a t) (u-v) s := (line_deriv v _ s).const_add x
    have h₃ := (h₁.comp_hasDerivAt s h₂).sub
      ((hasDerivAt_id' s).smul_const (p.derivSeries.sum x (u-v)))
    have h₄ := M.hasFDerivAt.comp_hasDerivAt s (N.hasFDerivAt.comp_hasDerivAt s h₃)
    have hf : HasDerivAt f
        (M (N (p.derivSeries.sum (x + a s) (u-v) -
          (1:ℂ) • p.derivSeries.sum x (u-v)))) s := h₄
    rw [one_smul, map_sub N, h.first_scalar hp hn hr', h.first_scalar hp hn hx'] at hf
    exact hf
  have hb (s : ℂ) (hs : s ∈ segment ℝ (0 : ℂ) 1) :
      ‖g s‖ ≤ constant m B A r * (‖M u‖ + ‖M v‖) * ‖N (u-v)‖ := by
    refine (h.weighted_derivative hp hm hr (ha s hs) _).trans ?_
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ (hp.constant_nonneg ((norm_nonneg _).trans h₀))) (norm_nonneg _)
    simp only [a, map_add, map_smul, map_sub]
    exact line_norm _ _ hs
  rw [FormalMultilinearSeries.fderiv_sum (hp.in_radius hx')]
  have hi := interval_bound hd hb
  simp only [f, a, zero_smul, one_smul, sub_zero, map_zero, add_zero,
    show v + (u-v) = u by abel, map_sub] at hi ⊢
  rwa [sub_right_comm] at hi

end Observations
end GsqgSingular.Horizontal.Series
