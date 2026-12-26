/- Jianuo Xu. CC BY 4.0. -/
module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# Holomorphic dependence of a dominated integral

A single integrable majorant controls the values on an open set.
Cauchy's estimate on nested discs gives a local majorant for slopes,
so no additional regularity in the integration variable is needed.
-/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace GsqgSingular.PeriodicYoung

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {U : Set ℂ}

theorem holomorphic_integral (hu : IsOpen U) {F : ℂ → X → ℂ} {b : X → ℝ}
    (hi : ∀ z ∈ U, Integrable (F z) μ) (hb : Integrable b μ)
    (hd : ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z => F z x) U)
    (hB : ∀ᵐ x ∂μ, ∀ z ∈ U, ‖F z x‖ ≤ b x) :
    DifferentiableOn ℂ (fun z => ∫ x, F z x ∂μ) U := by
  intro z hz
  obtain ⟨r,hr,hU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds hz)
  have hp := half_pos hr
  have hs (t : ℂ) (ht : t ∈ ball z (r/2)) : closedBall t (r/2) ⊆ U := by
    intro w hw
    exact hU (mem_closedBall.mpr (by linarith [dist_triangle w t z,mem_ball.mp ht,mem_closedBall.mp hw]))
  have hm (t : ℂ) (ht : t ∈ ball z (r/2)) : t ∈ U :=
    hs t ht (mem_closedBall_self hp.le)
  let D (x : X) := deriv (fun y => F y x) z
  let S (t : ℂ) (x : X) := slope (fun y => F y x) z t
  have he : ∀ᶠ t in 𝓝[≠] z, t ∈ ball z (r/2) :=
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hp)
  have ht : Tendsto (fun t => ∫ x, S t x ∂μ) (𝓝[≠] z) (𝓝 (∫ x, D x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => b x / (r/2))
      ?_ ?_ (hb.div_const _) ?_
    · filter_upwards [he] with t ht
      exact (((hi t (hm t ht)).sub (hi z hz)).smul ((t-z)⁻¹)).aestronglyMeasurable
    · filter_upwards [he,self_mem_nhdsWithin] with t ht hn
      filter_upwards [hd,hB] with x hx h
      have hpos : 0 < ‖t-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
      unfold S
      rw [slope_def_module,norm_smul,norm_inv,inv_mul_le_iff₀ hpos,mul_comm]
      apply (convex_ball z (r/2)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun w hw => (hx.differentiableAt (hu.mem_nhds (hm w hw))).hasDerivAt.hasDerivWithinAt)
        _ (mem_ball_self hp) ht
      intro w hw
      exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hp
        (hx.diffContOnCl_ball (hs w hw)) (fun u hu' => h u (hs w hw (sphere_subset_closedBall hu')))
    · filter_upwards [hd] with x hx
      exact hasDerivAt_iff_tendsto_slope.mp (hx.differentiableAt (hu.mem_nhds hz)).hasDerivAt
  have hd' : HasDerivAt (fun y => ∫ x, F y x ∂μ) (∫ x, D x ∂μ) z := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine ht.congr' ?_
    filter_upwards [he] with t h
    simp only [S,slope_def_module,integral_smul,integral_sub (hi t (hm t h)) (hi z hz)]
  exact hd'.differentiableAt.differentiableWithinAt

end GsqgSingular.PeriodicYoung
