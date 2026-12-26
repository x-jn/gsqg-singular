/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.StripLimitMain
public import GsqgSingular.FlowReduction
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# A flat profile cannot exhibit a drop without large higher derivatives

The norm of the word of derivatives is the norm on the period cell.
All segments used in the estimate lie in that cell.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Filter SmoothStability
open scoped Topology ContDiff

private theorem cell_of_three {x : Point} (h : ‖x‖ ≤ 3) : x ∈ cell := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at h
  rw [cell,← Icc_prod_Icc]
  exact ⟨abs_le.mp (h.1.trans Real.pi_gt_three.le),abs_le.mp (h.2.trans Real.pi_gt_three.le)⟩

private theorem op_two {f : Field} {x : Point} {a : ℝ} (ha : 0 ≤ a)
    (hc : ∀ d : Bool, |fderiv ℝ f x (Spatial.dir d)| ≤ a) : ‖fderiv ℝ f x‖ ≤ 2*a := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  rw [EnergyUnique.gradient_components]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Real.norm_eq_abs (fderiv ℝ f x (1,0)),
    Real.norm_eq_abs (fderiv ℝ f x (0,1))]
  exact (add_le_add
    (mul_le_mul (norm_fst_le z) (hc false) (abs_nonneg _) (norm_nonneg _))
    (mul_le_mul (norm_snd_le z) (hc true) (abs_nonneg _) (norm_nonneg _))).trans_eq (by ring)

theorem flat_increment {f : Smooth} {n : ℕ} {C a : ℝ}
    (hc : 0 ≤ C) (hf : f.val =ᶠ[𝓝 (0:Point)] (fun _ => a))
    (h : ∀ v : List Bool, v.length = n → ‖jet v f‖ ≤ C)
    {x : Point} (hx : ‖x‖ ≤ 3) :
    |f.val x - f.val 0| ≤ 2*C*(2*‖x‖)^n := by
  induction n generalizing f a x with
  | zero =>
    have hv (y : Point) (hy : ‖y‖ ≤ 3) : |f.val y| ≤ C := by
      rw [← Real.norm_eq_abs]
      exact ((jet [] f).norm_coe_le_norm ⟨y,cell_of_three hy⟩).trans (h [] rfl)
    rw [pow_zero,mul_one,two_mul]
    exact (abs_sub _ _).trans (add_le_add (hv _ hx) (hv _ (by norm_num)))
  | succ n ih =>
    have hder (y : Point) (hy : y ∈ Metric.closedBall 0 ‖x‖) :
        ‖fderiv ℝ f.val y‖ ≤ 2*(2*C*(2*‖x‖)^n) := by
      have hy' : ‖y‖ ≤ ‖x‖ := by simpa [Metric.mem_closedBall] using hy
      refine op_two (by positivity) ?_
      intro d
      have he : (Spatial.diff d f).val =ᶠ[𝓝 (0:Point)] (fun _ => 0) := by
        have hd : fderiv ℝ f.val =ᶠ[𝓝 (0:Point)] fderiv ℝ (fun _ : Point => a) := hf.fderiv
        filter_upwards [hd] with z hz
        change fderiv ℝ f.val z (Spatial.dir d) = 0
        rw [hz,fderiv_const_apply]
        rfl
      have hjet (v : List Bool) (hv : v.length = n) : ‖jet v (Spatial.diff d f)‖ ≤ C := by
        rw [← Spatial.jet_cons]
        exact h _ (by simp [hv])
      have hi := ih he hjet (hy'.trans hx)
      rw [show (Spatial.diff d f).val 0 = 0 from he.eq_of_nhds,sub_zero] at hi
      exact hi.trans (by gcongr)
    have hi := (convex_closedBall (0:Point) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => f.regular.1.differentiable (by simp) z) hder
      (Metric.mem_closedBall_self (norm_nonneg _)) (show x ∈ Metric.closedBall 0 ‖x‖ by simp)
    rw [Real.norm_eq_abs,sub_zero] at hi
    exact hi.trans_eq (by rw [pow_succ]; ring)

theorem flat_drop_bound {f : Smooth} {n : ℕ} {C a δ : ℝ}
    (hc : 0 ≤ C) (hf : f.val =ᶠ[𝓝 (0:Point)] (fun _ => f.val 0))
    (h : ∀ v : List Bool, v.length = n → ‖jet v f‖ ≤ C) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hd : Terminal.AreaDrop f.val a δ (1/2) 3) : a ≤ 4*C*(6*δ)^n := by
  obtain ⟨_,E,_,hE,he⟩ := hd
  have hn : E.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at hE
    simp only [MeasureTheory.measureReal_empty] at hE
    exact (by positivity : 0 < 1/2 * δ^2).not_ge hE
  obtain ⟨x,hx⟩ := hn
  obtain ⟨hr,hx⟩ := he x hx
  have hx' := (PV.norm_le_radius x).trans hr
  have hm : 2*‖x‖ ≤ 6*δ := by linarith
  have hinc := flat_increment hc hf h (hx'.trans (by linarith))
  have hcurr : |f.val x - f.val 0| ≤ 2*C*(6*δ)^n :=
    hinc.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm _) (by positivity))
  linarith only [hcurr,hx,neg_le_abs (f.val x-f.val 0)]

end GsqgSingular.OldFlow
end
