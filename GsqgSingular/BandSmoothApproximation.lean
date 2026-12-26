/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothPhase
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# Continuous evaluation from weighted convergence

The density is flat at the endpoints, so an unweighted inverse
inequality on the closed strip is unavailable. Every ball centered
on the strip nevertheless has strictly positive weighted mass. A
local derivative bound turns convergence in L² into convergence
at each point, including both endpoints.
-/

noncomputable section
open Set MeasureTheory Filter Real Metric
open scoped Topology InnerProductSpace ContDiff
namespace GsqgSingular.Band
namespace Smooth

variable {ε q R y r : ℝ} {φ : ℝ → ℝ} {P : Type*} [TopologicalSpace P]

theorem ball_mass (h : Bump ε φ) (hε : 0 < ε) (hy : y ∈ I ε) (hr : 0 < r) :
    0 < (density φ).real (ball y r) := by
  have hp := h.probability
  rw [measureReal_def]
  refine ENNReal.toReal_pos ?_ (measure_lt_top _ _).ne
  intro hn
  have he := h.eqOn_of_ae hε (f := fun z => min r (dist z y)) (g := fun _ => r)
    (by fun_prop) (by fun_prop) ((measure_eq_zero_iff_ae_notMem.mp hn).mono fun _ hz =>
      min_eq_left (not_lt.mp hz))
  have hc : min r (dist y y) = r := he hy
  rw [dist_self,min_eq_right hr.le] at hc
  exact hr.ne hc

theorem eval_close {ν : Measure ℝ} [IsFiniteMeasure ν] {u v : Space ν}
    {f g : ℝ → ℝ} (hf : f =ᵐ[ν] u) (hg : g =ᵐ[ν] v)
    (hr : 0 < r) {δ : ℝ}
    (hh : ‖u-v‖^2 < ν.real (ball y δ) * r^2) :
    ∃ z ∈ ball y δ, dist (f z) (g z) < r := by
  by_contra! hn
  let A := ball y δ
  have hi : Integrable (A.indicator fun _ => r^2) ν :=
    (integrable_const _).indicator measurableSet_ball
  have hj := (Lp.memLp (u-v)).integrable_sq
  have h₁ := integral_mono_ae hi hj (by
    filter_upwards [hf,hg,Lp.coeFn_sub u v] with z h₁ h₂ h₃
    by_cases hz : z ∈ A
    · rw [indicator_of_mem hz,h₃,Pi.sub_apply,← h₁,← h₂,← sq_abs (f z - g z)]
      exact pow_le_pow_left₀ hr.le (by simpa [Real.dist_eq] using hn z hz) 2
    rw [indicator_of_notMem hz]
    exact sq_nonneg _)
  rw [integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul] at h₁
  change ν.real A * r^2 ≤ mass ν (u-v : Space ν) at h₁
  rw [mass_space] at h₁
  exact not_lt.mpr h₁ hh

theorem modulus {g : ℝ → ℝ} {C : ℝ} (hg : Differentiable ℝ g)
    (hb : ∀ z, ‖deriv g z‖ ≤ C) (x y : ℝ) :
    dist (g x) (g y) ≤ C*dist x y := by
  rw [dist_eq_norm,dist_eq_norm]
  exact convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hg x) (fun x _ => hb x) (mem_univ _) (mem_univ _)

theorem compare_close {x₁ y₁ x₂ y₂ r : ℝ}
    (h₁ : dist x₁ y₁ < r/3) (h₂ : dist x₂ y₂ < r/3)
    (h₃ : dist y₁ y₂ < r/3) : dist x₁ x₂ < r := by
  linarith only [dist_triangle x₁ y₁ x₂,dist_triangle y₁ y₂ x₂,h₁,h₃,
    show dist y₂ x₂ < r/3 from (dist_comm _ _).trans_lt h₂]

theorem spatial_modulus {F : P → ℝ → ℝ} {b : P → ℝ}
    (hd : ∀ p, Differentiable ℝ (F p)) (hb : Continuous b)
    (h : ∀ p z, ‖deriv (F p) z‖ ≤ b p) (p : P) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ᶠ u in 𝓝 p, ∀ x y, dist x y < δ → dist (F u x) (F u y) < r := by
  let C := b p + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos
    ((norm_nonneg _).trans (h p 0)) zero_lt_one
  refine ⟨r/C,div_pos hr hC,?_⟩
  filter_upwards [hb.continuousAt.eventually (gt_mem_nhds (show b p < C by unfold C; linarith))]
    with u hu
  intro x y hx
  refine (modulus (hd u) (h u) x y).trans_lt ?_
  exact (mul_le_mul_of_nonneg_right hu.le dist_nonneg).trans_lt
    ((lt_div_iff₀' hC).mp hx)

theorem point_eval {G : P → Space (density φ)} {F : P → ℝ → ℝ} {b : P → ℝ}
    (h : Bump ε φ) (hε : 0 < ε) (hG : Continuous G)
    (he : ∀ p, F p =ᵐ[density φ] G p)
    (hd : ∀ p, Differentiable ℝ (F p)) (hb : Continuous b)
    (hh : ∀ p z, ‖deriv (F p) z‖ ≤ b p) (hy : y ∈ I ε) :
    Continuous (fun p => F p y) := by
  have hp := h.probability
  rw [continuous_iff_continuousAt]
  intro p
  refine Metric.tendsto_nhds.mpr fun r hr => ?_
  have hr' : 0 < r/3 := by positivity
  obtain ⟨δ,hδ,h₀⟩ := spatial_modulus hd hb hh p hr'
  have hmass := ball_mass h hε hy hδ
  have hc : Continuous (fun u => ‖G u-G p‖^2) := (hG.sub continuous_const).norm.pow 2
  have hl : ‖G p-G p‖^2 < (density φ).real (ball y δ)*(r/3)^2 := by
    rw [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity
  filter_upwards [h₀,hc.continuousAt.eventually (gt_mem_nhds hl)] with u hu hu'
  obtain ⟨z,hz,hz'⟩ := eval_close (he u) (he p) hr' hu'
  have hdist := (dist_comm y z).trans_lt (mem_ball.mp hz)
  exact compare_close (hu y z hdist) (h₀.self_of_nhds y z hdist) hz'

end Smooth
end GsqgSingular.Band
