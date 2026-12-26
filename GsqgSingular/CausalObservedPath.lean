/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedKernel

@[expose] public section

/-!
# Variation of kernel entries along moving labels

A short interval suffices. The velocity need only satisfy the radial
bound on the path under consideration. No velocity gradient enters the
estimate. The short-interval restriction is removed by midpoint subdivision.
-/

noncomputable section

open Set
open scoped ContDiff
namespace GsqgSingular.Causal.Observed
open PV PV.Convolution

/-- A short-time Lipschitz estimate with the same constant at every
starting point extends to the entire interval without a loss. -/
theorem extend_short {E : Type*} [NormedAddCommGroup E] {F : ℝ → E}
    {S D K : ℝ}
    (h : ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 S, s ≤ t → D * (t-s) ≤ 1/8 →
      ‖F t - F s‖ ≤ K * (t-s)) :
    ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 S, ‖F t - F s‖ ≤ K * |t-s| := by
  have hstep (n : ℕ) : ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 S,
      s ≤ t → D * (t-s) ≤ 2^n/8 → ‖F t - F s‖ ≤ K * (t-s) := by
    induction n with
    | zero => simpa only [pow_zero] using h
    | succ n ih =>
      intro s hs t ht hst hlen
      rw [pow_succ] at hlen
      let m := (s+t)/2
      have hsm : s ≤ m := by unfold m; linarith
      have hmt : m ≤ t := by unfold m; linarith
      have hm : m ∈ Icc 0 S := ⟨hs.1.trans hsm, hmt.trans ht.2⟩
      have h₁ := ih s hs m hm hsm (by unfold m; linarith only [hlen])
      have h₂ := ih m hm t ht hmt (by unfold m; linarith only [hlen])
      rw [← dist_eq_norm]
      refine (dist_triangle (F t) (F m) (F s)).trans ?_
      rw [dist_eq_norm, dist_eq_norm]
      exact (add_le_add h₂ h₁).trans_eq (by ring)
  have he (s) (hs : s ∈ Icc 0 S) (t) (ht : t ∈ Icc 0 S) (hst : s ≤ t) :
      ‖F t - F s‖ ≤ K * |t-s| := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (8*D*(t-s)) (show (1:ℝ) < 2 by norm_num)
    rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hstep n s hs t ht hst (by linarith)
  intro s hs t ht
  rcases le_total s t with hst | hts
  · exact he s hs t ht hst
  · rw [norm_sub_rev, abs_sub_comm]
    exact he t ht s hs hts

variable {α D C s t : ℝ} {Z V : ℝ → Point}

/-- On an interval short relative to the radial speed bound, the trajectory
keeps a fixed fraction of its initial distance from the centre. -/
theorem radius_floor (hD : 0 ≤ D) (hst : s ≤ t) (hsmall : D*(t-s) ≤ 1/8)
    (hZ : ∀ r ∈ Icc s t, HasDerivWithinAt Z (V r) (Icc s t) r)
    (hv : ∀ r ∈ Icc s t, ‖V r‖ ≤ D * radius (Z r)) :
    ∀ r ∈ Icc s t, radius (Z s)/4 ≤ radius (Z r) := by
  have hc : ContinuousOn Z (Icc s t) := fun r hr => (hZ r hr).continuousWithinAt
  obtain ⟨p,hp,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hst) hc.norm
  have hb (r) (hr : r ∈ Icc s t) : ‖V r‖ ≤ 2*D*‖Z p‖ := by
    apply (hv r hr).trans
    rw [mul_comm 2 D, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((radius_le_twice _).trans
      (mul_le_mul_of_nonneg_left (hm hr) zero_le_two)) hD
  have hd (r) (hr : r ∈ Icc s t) : ‖Z r-Z s‖ ≤ ‖Z p‖/4 := by
    have h := (convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le hZ hb
      (left_mem_Icc.mpr hst) hr
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr.1)] at h
    have hl := (mul_le_mul_of_nonneg_left (by linarith [hr.2] : r-s ≤ t-s) hD).trans hsmall
    exact h.trans (by linarith only [mul_le_mul_of_nonneg_right hl (norm_nonneg (Z p))])
  have hu : ‖Z p‖ ≤ 2*‖Z s‖ := by
    linarith only [norm_sub_norm_le (Z p) (Z s), hd p hp, norm_nonneg (Z p)]
  intro r hr
  have hl := hd r hr
  rw [norm_sub_rev] at hl
  linarith only [hu, hl, norm_sub_norm_le (Z s) (Z r), radius_le_twice (Z s),
    norm_le_radius (Z r)]

/-- A single constant independent of the time interval, label and strip. -/
theorem entry_variation (ha : 1 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D s t : ℝ} {Z V : ℝ → Point}, 0 ≤ D → s ≤ t →
      D*(t-s) ≤ 1/8 → (∀ r ∈ Icc s t, HasDerivWithinAt Z (V r) (Icc s t) r) →
      (∀ r ∈ Icc s t, ‖V r‖ ≤ D * radius (Z r)) → 0 < radius (Z s) →
      ∀ i v, |entryKernel α i v (Z t) - entryKernel α i v (Z s)| ≤
        C * D * (t-s) * ‖v‖ * radius (Z s) ^ (-2-α) := by
  obtain ⟨B, hB, hb⟩ := physicalKernel_second_bound ha
  let C := B * (1/4 : ℝ) ^ (-2-α)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  intro D s t Z V hD hst hsmall hZ hv hstart i v
  have hf := radius_floor hD hst hsmall hZ hv
  let G := fderiv ℝ (physicalKernel α i)
  let F := fun r => G (-(Z r))
  let F' := fun r => fderiv ℝ G (-(Z r)) (-(V r))
  have hp (r) (hr : r ∈ Icc s t) : 0 < radius (Z r) :=
    lt_of_lt_of_le (by positivity) (hf r hr)
  have hf' (r) (hr : r ∈ Icc s t) : HasDerivWithinAt F (F' r) (Icc s t) r := by
    have hz : -(Z r) ≠ 0 := by
      intro hz
      have hy := hp r hr
      rw [neg_eq_zero.mp hz] at hy
      simp [radius, sqLen] at hy
    have hg : DifferentiableAt ℝ G (-(Z r)) :=
      ((physicalKernel_smoothAt α i hz).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    exact hg.hasFDerivAt.comp_hasDerivWithinAt r (hZ r hr).neg
  have bound (r) (hr : r ∈ Icc s t) : ‖F' r‖ ≤ C * D * radius (Z s)^(-2-α) := by
    have hy := hp r hr
    have hg := hb i (-(Z r)) (by rwa [radius_neg])
    rw [radius_neg] at hg
    unfold F'
    refine ((fderiv ℝ G (-(Z r))).le_opNorm _).trans ?_
    rw [norm_neg]
    calc
      _ ≤ B * radius (Z r)^(-3-α) * (D * radius (Z r)) :=
        mul_le_mul hg (hv r hr) (norm_nonneg _) (by positivity)
      _ = B * D * radius (Z r)^(-2-α) := by
        rw [show -2-α = -3-α+1 by ring, Real.rpow_add_one hy.ne']
        ring
      _ ≤ B * D * (radius (Z s)/4)^(-2-α) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
          (hf r hr) (by linarith)) (by positivity)
      _ = C * D * radius (Z s)^(-2-α) := by
        rw [show radius (Z s)/4 = (1/4)*radius (Z s) by ring,
          Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/4) hstart.le]
        unfold C
        ring
  have he := (convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le hf' bound
    (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] at he
  rw [← Real.norm_eq_abs]
  change ‖(F t - F s) v‖ ≤ _
  exact ((F t - F s).le_opNorm _).trans ((mul_le_mul_of_nonneg_right he
    (norm_nonneg v)).trans_eq (by ring))

end GsqgSingular.Causal.Observed
