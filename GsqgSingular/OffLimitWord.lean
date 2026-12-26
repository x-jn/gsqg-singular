/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OffLimitSpec
public import Mathlib.Analysis.Calculus.ContDiff.Comp

@[expose] public section

/-! # Converting coordinate bounds on a ball to multilinear norms -/

noncomputable section
open Filter Set Metric
open scoped ContDiff Topology
namespace GsqgSingular.OffCenter

open SmoothStability SmoothLimit

/- The factor of two at each step is the same as in
   MovingProfile.op_bound. Here the coordinate word is ordered
   as in the topology of smooth initial data. -/
private theorem two_axes (A : Point →L[ℝ] ℝ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ d : Bool, ‖A (Spatial.dir d)‖ ≤ b) : ‖A‖ ≤ 2 * b := by
  refine A.opNorm_le_bound (by positivity) fun y => ?_
  have he : A y = y.1 • A (Spatial.dir false) + y.2 • A (Spatial.dir true) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp [Spatial.dir]
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul]
  exact (add_le_add (mul_le_mul (norm_fst_le y) (h false) (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (norm_snd_le y) (h true) (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)

theorem norm_of_words {g : Field} {m : ℕ} {x : Point} {B : ℝ}
    (hg : ContDiff ℝ ∞ g) (hB : 0 ≤ B)
    (h : ∀ w : List Bool, w.length = m → |differential w g x| ≤ B) :
    ‖iteratedFDeriv ℝ m g x‖ ≤ 2^m * B := by
  induction m generalizing g with
  | zero =>
    rw [norm_iteratedFDeriv_zero, pow_zero, one_mul]
    exact h [] rfl
  | succ m ih =>
    have hd : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
    rw [← norm_iteratedFDeriv_fderiv]
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
    rw [pow_succ', mul_assoc 2 (2^m) B, mul_assoc 2 (2^m*B)]
    refine two_axes _ (by positivity) fun d => ?_
    let u : Field := fun z => fderiv ℝ g z (Spatial.dir d)
    have hu : ContDiff ℝ ∞ u := hd.clm_apply contDiff_const
    have h₁ := ih hu (fun w hw => h (d :: w) (by simp [hw]))
    have h₂ := ((iteratedFDeriv ℝ m u x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right h₁ (by positivity))
    unfold u at h₂
    rw [iteratedFDeriv_clm_apply_const_apply hd (by simp)] at h₂
    exact h₂

theorem LocalBounds.operators {T : ℝ} {F : ℕ → Path}
    (hb : LocalBounds T F) (hF : ∀ n, ∀ t ∈ Ico 0 T, ContDiff ℝ ∞ (F n t))
    {x : Point} (hx : x ∉ range lattice) :
    ∃ r > 0, ∃ C : ℕ → ℝ, ∀ m : ℕ, ∀ᶠ n in atTop,
      ∀ t ∈ Ico 0 T, ∀ y ∈ ball x r, ‖iteratedFDeriv ℝ m (F n t) y‖ ≤ C m := by
  obtain ⟨r,hr,H⟩ := hb x hx
  choose B hB using H
  refine ⟨r,hr,fun m => 2^m * |B m|,fun m => ?_⟩
  filter_upwards [hB m] with n hn
  intro t ht y hy
  exact norm_of_words (hF n t ht) (abs_nonneg _) (fun w hw =>
    (hn t ht w hw.le y (ball_subset_closedBall hy)).trans (le_abs_self _))

end GsqgSingular.OffCenter
