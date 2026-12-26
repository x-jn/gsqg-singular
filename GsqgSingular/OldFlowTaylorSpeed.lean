/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowRaised
public import GsqgSingular.CausalObservedWind
public import GsqgSingular.OldFieldSetup

@[expose] public section

/-!
# Uniform Taylor remainder for the actual old velocity

The marked subsums are compact in the smooth topology. We use two
velocity derivatives only on the closed unit ball of the lift. The
first derivative to be subtracted is the observed matrix itself.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Filter SmoothStability TorusFlow Scales FiniteHistory MovingFrame
open TrialUpdate (Domain)
open Causal.Observed (matrix speed speed_zero speed_solenoidal matrix_speed)
open scoped ContDiff
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {α b first c C A : ℝ} {K : ℕ → ℝ}

theorem speed_remainder {V : Point → Point} (hv : ContDiff ℝ ∞ V)
    (h₀ : V 0 = 0) (ha : 0 ≤ A)
    (h : ∀ u : Point, ‖u‖ ≤ 1 → ‖fderiv ℝ (fderiv ℝ V) u‖ ≤ A)
    (z : Point) (hz : ‖z‖ ≤ 1) :
    ‖V z - fderiv ℝ V 0 z‖ ≤ A * ‖z‖^2 := by
  let D := Metric.closedBall (0:Point) ‖z‖
  have hd : Convex ℝ D := convex_closedBall _ _
  have h0 : (0:Point) ∈ D := Metric.mem_closedBall_self (norm_nonneg z)
  have hz' : z ∈ D := mem_closedBall_zero_iff.mpr le_rfl
  have hh (u : Point) (hu : u ∈ D) :
      ‖fderiv ℝ V u - fderiv ℝ V 0‖ ≤ A*‖z‖ := by
    have he := hd.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => (hv.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y)
      (fun y hy => h y ((mem_closedBall_zero_iff.mp hy).trans hz)) h0 hu
    rw [sub_zero] at he
    exact he.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hu) ha)
  have h₁ (u : Point) (_ : u ∈ D) : HasFDerivWithinAt V (fderiv ℝ V u) D u :=
    (hv.differentiable (by simp) u).hasFDerivAt.hasFDerivWithinAt
  have hh' := hd.norm_image_sub_le_of_norm_hasFDerivWithin_le' h₁ hh h0 hz'
  simpa only [h₀,sub_zero,mul_assoc,sq] using hh'

theorem Survives.taylor (h : Survives α b first c C K)
    (ha : 1 < α) (hu : α < 2) (hb : 0 < b) (hf : 0 < first) (hc : 0 < c) :
    ∃ A > 0, ∀ (B : ℝ) (n : ℕ) (x : Domain α b first c C K) (i : ℕ),
      ∀ t ∈ Icc 0 (T b), ∀ z : Point, ‖z‖ ≤ 1 →
      ‖speed ha hu.le B (T_pos b) n x i t z - matrix ha hu.le B (T_pos b) n x i t z‖ ≤
        A * ‖z‖^2 := by
  obtain ⟨Z,hZ,hmem⟩ := h.marked ha hu.le hb hf hc
  let J (p : Smooth × Point) := ‖fderiv ℝ (fderiv ℝ (Synthesis.velocity α p.1.val)) p.2‖
  have hJ : Continuous J := (family_vector (continuous_drift hu.le)).deriv.deriv.continuous.norm
  obtain ⟨M,hM⟩ := (hZ.prod (isCompact_closedBall (0:Point) 1)).bddAbove_image hJ.continuousOn
  have hp := zero_lt_one.trans_le (le_max_left (1:ℝ) M)
  refine ⟨max 1 M,hp,?_⟩
  intro B n x i t ht z hz
  let s := Finset.range (i+1)
  let q := mark ha hu.le B n x s ⟨t,ht⟩
  have he : speed ha hu.le B (T_pos b) n x i t = Synthesis.velocity α q.val :=
    (mark_velocity ha hu.le B n x s ⟨t,ht⟩).symm
  rw [matrix_speed ha hu.le B (T_pos b) n x i ht]
  refine speed_remainder (speed_solenoidal ha hu B (T_pos b) n x i ht).smooth
    (speed_zero ha hu B (T_pos b) n x i ht) hp.le ?_ z hz
  intro u hu'
  rw [he]
  exact (hM (mem_image_of_mem J (show (q,u) ∈ Z ×ˢ Metric.closedBall 0 1 from
    ⟨hmem B n x s ⟨t,ht⟩,mem_closedBall_zero_iff.mpr hu'⟩))).trans (le_max_right _ _)

theorem residual_control {δ E R w M : ℝ} {U V : Point → Point} {D : Mat} {e : Point}
    (hδ : 0 < δ) (hw : 0 < w) (hR : 0 ≤ R) (he : dot e e = 1)
    (ha : 0 ≤ A) (hm : 0 ≤ M) (h₁ : δ ≤ E*w) (h₂ : w ≤ E*δ) (hr : 2*E*w*R ≤ 1)
    (hv : ∀ z : Point, ‖z‖ ≤ 1 → ‖V z - D z‖ ≤ A * ‖z‖^2)
    (hu : ∀ z : Point, ‖z‖ ≤ 1 → ‖U z - V z‖ ≤ M * w^2)
    (x : Point) (hx : ‖x‖ ≤ R) :
    ‖OldField.scaled δ e D U x‖ ≤ (2*M*E)*w + (8*A*E)*(w*R^2) := by
  let z := (δ • rotation e) x
  have hz : ‖z‖ ≤ 2*δ*R := by
    change ‖(δ • rotation e) x‖ ≤ _
    refine ((δ • rotation e).le_opNorm x).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
    exact mul_le_mul ((mul_le_mul_of_nonneg_left (OldField.norm_rotation he) hδ.le).trans_eq
      (mul_comm δ 2)) hx (norm_nonneg x) (by positivity)
  have hz' : ‖z‖ ≤ 1 := hz.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₁ zero_le_two) hR).trans (by rwa [← mul_assoc]))
  have hh : ‖U z - D z‖ ≤ M*w^2 + A*(2*δ*R)^2 := by
    rw [← sub_add_sub_cancel (U z) (V z) (D z)]
    exact (norm_add_le _ _).trans (add_le_add (hu z hz') ((hv z hz').trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz _) ha)))
  change ‖(δ⁻¹ • transpose e) (U z - D z)‖ ≤ _
  refine ((δ⁻¹ • transpose e).le_opNorm _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hδ),mul_assoc]
  apply (inv_mul_le_iff₀ hδ).mpr
  refine (mul_le_mul (OldField.norm_transpose he) hh (norm_nonneg _) zero_le_two).trans ?_
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*M*w by positivity)
  have h₄ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 8*A*δ*R^2 by positivity)
  linarith only [h₃,h₄]

end GsqgSingular.OldFlow
end
