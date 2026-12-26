/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OffLimitSingular
public import GsqgSingular.BareTangentCell
public import Mathlib.Analysis.Normed.Affine.Convex

@[expose] public section

/-! # Large derivatives at regular points of the terminal face -/

noncomputable section
open Filter Set Metric
open scoped ContDiff Topology
namespace GsqgSingular.OffCenter

open scoped Real NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Point → E}
  {L r α : ℝ}

set_option maxHeartbeats 900000

/-- A uniform bound on the puncture gives the same Lipschitz constant
on the full ball. For a segment through zero, differentiate only up to
the open end of each half and use continuity at the missing endpoint. -/
theorem lipschitz_puncture (hc : Continuous f) (hr : 0 < r) (hL : 0 ≤ L)
    (h : ∀ x ∈ ball (0 : Point) r, x ≠ 0 →
      DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x‖ ≤ L) :
    LipschitzOnWith ⟨L,hL⟩ f (ball (0 : Point) r) := by
  have h₀ (x : Point) (hx : x ∈ ball (0 : Point) r) :
      dist (f 0) (f x) ≤ L * dist (0 : Point) x := by
    by_cases hz : x = 0
    · simp [hz]
    let g := (AffineMap.lineMap x (0 : Point) : ℝ → Point)
    have hg : MapsTo g (Icc 0 1) (ball (0 : Point) r) :=
      (convex_ball _ _).mapsTo_lineMap hx (mem_ball_self hr)
    have hn (t : ℝ) (ht : t ∈ Ico 0 1) : g t ≠ 0 := by
      simp only [g,AffineMap.lineMap_apply_module,smul_zero,add_zero]
      exact smul_ne_zero (sub_pos.mpr ht.2).ne' hz
    have hgf : Continuous (f ∘ g) := hc.comp
      (continuous_iff_continuousAt.mpr fun _ => AffineMap.hasDerivAt_lineMap.continuousAt)
    have hD (t : ℝ) (ht : t ∈ Ico 0 1) :
        HasDerivWithinAt (f ∘ g) (fderiv ℝ f (g t) (0-x)) (Ici t) t :=
      ((h _ (hg (Ico_subset_Icc_self ht)) (hn t ht)).1.hasFDerivAt.comp_hasDerivAt t
        AffineMap.hasDerivAt_lineMap).hasDerivWithinAt
    have hb (t : ℝ) (ht : t ∈ Ico 0 1) :
        ‖fderiv ℝ f (g t) (0-x)‖ ≤ L * ‖0-x‖ :=
      ContinuousLinearMap.le_of_opNorm_le _
        (h _ (hg (Ico_subset_Icc_self ht)) (hn t ht)).2 _
    rw [dist_eq_norm,dist_eq_norm]
    simpa only [Function.comp_apply,g,AffineMap.lineMap_apply_one,AffineMap.lineMap_apply_zero,
      sub_zero,mul_one] using norm_image_sub_le_of_norm_deriv_right_le_segment
        hgf.continuousOn hD hb 1 (right_mem_Icc.mpr zero_le_one)
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  change dist (f x) (f y) ≤ L * dist x y
  by_cases hs : (0 : Point) ∈ segment ℝ x y
  · rw [← dist_add_dist_of_mem_segment hs,mul_add]
    refine (dist_triangle _ (f 0) _).trans (add_le_add ?_ (h₀ y hy))
    rw [dist_comm (f x),dist_comm x]
    exact h₀ x hx
  have hh (z : Point) (hz : z ∈ segment ℝ x y) :=
    h z ((convex_ball _ _).segment_subset hx hy hz) (fun he => hs (he ▸ hz))
  rw [dist_eq_norm,dist_eq_norm]
  exact (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hh z hz).1) (fun z hz => (hh z hz).2) (right_mem_segment ..)
      (left_mem_segment ..)

/-- Each threshold is witnessed strictly off the singular lattice. -/
theorem large_regular_derivative (hc : Continuous f)
    (hd : ∀ x ∉ range lattice, DifferentiableAt ℝ f x)
    (hn : ∀ W ∈ 𝓝 (0 : Point), ∀ C : ℝ≥0, ¬ LipschitzOnWith C f W)
    (hr : 0 < r) (hL : 0 < L) :
    ∃ x : Point, x ∉ range lattice ∧ ‖x‖ < r ∧ L < ‖fderiv ℝ f x‖ := by
  by_contra! hb
  let s := min r (2*π)
  have hs : 0 < s := lt_min hr (by positivity)
  apply hn _ (ball_mem_nhds 0 hs) ⟨L,hL.le⟩
  apply lipschitz_puncture hc hs hL.le
  intro x hx hne
  rw [mem_ball,dist_zero_right] at hx
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hx
  have hoff : x ∉ range lattice := by
    rintro ⟨k,rfl⟩
    exact hne (BareTangent.norm_lattice_small h₂)
  exact ⟨hd x hoff,hb x hoff h₁⟩

theorem critical_gradient_nonlip {z : Field} (ha : 1 < α) (hu : α ≤ 2)
    (hn : ¬ StripLimit.CriticalAtZero α z) :
    ∀ W ∈ 𝓝 (0 : Point), ∀ C : ℝ≥0, ¬ LipschitzOnWith C (fderiv ℝ z) W := by
  intro W hW C hl
  obtain ⟨u,hu',hm⟩ := Metric.mem_nhds_iff.mp hW
  apply hn
  refine ⟨C+1,by positivity,min u 1,lt_min hu' one_pos,?_⟩
  intro x hx
  obtain ⟨hx',hx₁⟩ := lt_min_iff.mp hx
  have h := hl.dist_le_mul x (hm (by rwa [mem_ball,dist_zero_right])) 0 (mem_of_mem_nhds hW)
  rw [dist_zero_right,dist_eq_norm] at h
  apply h.trans
  refine mul_le_mul (le_add_of_nonneg_right zero_le_one) ?_ (norm_nonneg _) (by positivity)
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
    (norm_nonneg x) hx₁.le (sub_nonneg.mpr ha.le) (show α - 1 ≤ 1 by linarith)

end GsqgSingular.OffCenter
