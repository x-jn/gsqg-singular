/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedCurvatureRows
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

@[expose] public section

/-!
# Classical differentiability of the terminal velocity off the lattice

A short spatial step controls the derivatives of two smooth slices
by their uniform difference and a common derivative modulus. The
completeness argument takes place in the space of actual derivatives.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace GsqgSingular.Causal.Observed.EndMap

open MovingFrame

variable {v : Velocity} {x y : Point} {P r K h ε : ℝ}

theorem derivative_short_step {w : Point → Point} (hw : Differentiable ℝ w)
    (hh : 0 < h) (hK : 0 < K)
    (hd : ∀ z ∈ closedBall y h,
      ‖fderiv ℝ w z - fderiv ℝ w y‖ ≤ K * h)
    (hs : ∀ z, ‖w z‖ < ε * h / 4) (he : K * h ≤ ε/2) :
    ‖fderiv ℝ w y‖ < ε := by
  obtain ⟨e,he',hl⟩ := Terminal.norm_witness (fderiv ℝ w y)
  let q := y + h • e
  have hq : q-y = h • e := add_sub_cancel_left _ _
  have hq' : ‖q-y‖ ≤ h := by
    rw [hq,norm_smul,Real.norm_eq_abs,abs_of_pos hh]
    exact mul_le_of_le_one_right hh.le he'
  have hr := (convex_closedBall y h).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hw z) hd (mem_closedBall_self hh.le) (show q ∈ closedBall y h by
      rwa [mem_closedBall,dist_eq_norm])
  have hr' := hr.trans ((mul_le_mul_of_nonneg_left hq' (mul_pos hK hh).le).trans
    (mul_le_mul_of_nonneg_right he hh.le))
  have hm := (norm_sub_norm_le (fderiv ℝ w y (q-y)) (w q - w y)).trans
    ((norm_sub_rev _ _).le.trans hr')
  rw [hq,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hh] at hm
  apply lt_of_mul_lt_mul_left _ hh.le
  linarith only [hm,hs y,hs q,norm_sub_le (w q) (w y),mul_le_mul_of_nonneg_left hl hh.le]

theorem gradient_cauchy (hP : 0 < P) (hr : 0 < r) (hK : 0 < K)
    (hv : TendstoUniformly v (v P) (𝓝[<] P))
    (hd : ∀ t ∈ Ico 0 P, Differentiable ℝ (v t))
    (hl : ∀ t ∈ Ico 0 P, ∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r,
      ‖fderiv ℝ (v t) y - fderiv ℝ (v t) z‖ ≤ K * dist y z) :
    UniformCauchySeqOn (fun t => fderiv ℝ (v t)) (𝓝[<] P) (ball x (r/2)) := by
  intro U hu
  obtain ⟨ε,hε,hU⟩ := Metric.mem_uniformity_dist.mp hu
  let h := min (r/2) (ε/(4*K))
  have hh : 0 < h := lt_min (by positivity) (by positivity)
  have h₁ : h ≤ r/2 := min_le_left _ _
  have h₂ : 2*K*h ≤ ε/2 := by
    have h' := (le_div_iff₀ (by positivity : 0 < 4*K)).mp
      (show h ≤ ε/(4*K) from min_le_right _ _)
    linarith only [h']
  have hs : ∀ᶠ t in 𝓝[<] P, t ∈ Ico 0 P ∧ ∀ z, dist (v P z) (v t z) < ε*h/8 :=
    (show ∀ᶠ t in 𝓝[<] P, t ∈ Ico 0 P from Ico_mem_nhdsLT hP).and
      (Metric.tendstoUniformly_iff.mp hv _ (by positivity))
  filter_upwards [tendsto_fst.eventually hs,tendsto_snd.eventually hs] with a h₃ h₄
  intro y hy
  apply hU
  rw [dist_eq_norm]
  have hw := (hd a.1 h₃.1).sub (hd a.2 h₄.1)
  have hD (z : Point) :
      fderiv ℝ (v a.1 - v a.2) z = fderiv ℝ (v a.1) z - fderiv ℝ (v a.2) z :=
    fderiv_sub (hd _ h₃.1 z) (hd _ h₄.1 z)
  rw [← hD]
  refine derivative_short_step hw hh (by positivity) ?_ ?_ h₂
  · intro z hz
    have hy' : y ∈ closedBall x r := (mem_ball.mp hy).le.trans (half_le_self hr.le)
    have hz' : z ∈ closedBall x r := (dist_triangle z y x).trans
      (by linarith only [mem_closedBall.mp hz,mem_ball.mp hy,h₁])
    rw [hD,hD,sub_sub_sub_comm]
    refine (norm_sub_le _ _).trans ?_
    have h₅ := (hl _ h₃.1 z hz' y hy').trans (mul_le_mul_of_nonneg_left
      (mem_closedBall.mp hz) hK.le)
    have h₆ := (hl _ h₄.1 z hz' y hy').trans (mul_le_mul_of_nonneg_left
      (mem_closedBall.mp hz) hK.le)
    linarith only [h₅,h₆]
  intro z
  rw [Pi.sub_apply,← dist_eq_norm]
  refine (dist_triangle _ (v P z) _).trans_lt ?_
  rw [dist_comm _ (v P z)]
  linarith only [h₃.2 z,h₄.2 z]

theorem Curvature.gradient (h : Curvature P v) (hP : 0 < P)
    (hv : TendstoUniformly v (v P) (𝓝[<] P))
    (hd : ∀ t ∈ Ico 0 P, Differentiable ℝ (v t))
    {x : Point} (hx : x ∉ range lattice) :
    ∃ r > 0, (∀ y ∈ ball x r, DifferentiableAt ℝ (v P) y) ∧
      TendstoUniformlyOn (fun t => fderiv ℝ (v t)) (fderiv ℝ (v P)) (𝓝[<] P) (ball x r) := by
  obtain ⟨r,hr,K,hK,hl⟩ := h x hx
  have hc := gradient_cauchy hP hr hK hv hd hl
  let D := fun y => limUnder (𝓝[<] P) (fun t => fderiv ℝ (v t) y)
  have hD : TendstoUniformlyOn (fun t => fderiv ℝ (v t)) D (𝓝[<] P) (ball x (r/2)) :=
    hc.tendstoUniformlyOn_of_tendsto fun _ hy => (hc.cauchy_map hy).le_nhds_lim
  have he (y : Point) (hy : y ∈ ball x (r/2)) : HasFDerivAt (v P) (D y) y := by
    have h₁ : ∀ᶠ s : ℝ × Point in (𝓝[<] P) ×ˢ 𝓝 y,
        HasFDerivAt (v s.1) (fderiv ℝ (v s.1) s.2) s.2 :=
      (tendsto_fst.eventually
        (show ∀ᶠ t in 𝓝[<] P, t ∈ Ico 0 P from Ico_mem_nhdsLT hP)).mono
          (fun s hs => (hd _ hs _).hasFDerivAt)
    exact hasFDerivAt_of_tendstoUniformlyOnFilter
      (hD.tendstoUniformlyOnFilter.mono_right
        (le_principal_iff.mpr (isOpen_ball.mem_nhds hy))) h₁
          (Eventually.of_forall fun z => hv.tendsto_at z)
  exact ⟨r/2,half_pos hr,fun y hy => (he y hy).differentiableAt,
    hD.congr_right (fun y hy => (he y hy).fderiv.symm)⟩

theorem Curvature.at_point (h : Curvature P v) (hP : 0 < P)
    (hv : TendstoUniformly v (v P) (𝓝[<] P))
    (hd : ∀ t ∈ Ico 0 P, Differentiable ℝ (v t))
    {x : Point} (hx : x ∉ range lattice) :
    DifferentiableAt ℝ (v P) x ∧
      Tendsto (fun t => fderiv ℝ (v t) x) (𝓝[<] P) (𝓝 (fderiv ℝ (v P) x)) := by
  obtain ⟨_,hr,h₁,h₂⟩ := h.gradient hP hv hd hx
  exact ⟨h₁ x (mem_ball_self hr),h₂.tendsto_at (mem_ball_self hr)⟩

end GsqgSingular.Causal.Observed.EndMap
