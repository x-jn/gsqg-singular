/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedInterpolation
public import GsqgSingular.CausalObservedScales
public import GsqgSingular.GlobalEnergyDefs

@[expose] public section

/-!
# From coordinate bounds to a radial estimate

The L² neighbourhood is needed only as far as a fixed multiple of
the a priori scaled derivative bound. A second derivative estimate on
the actual profile suffices.
-/

noncomputable section
open Set MeasureTheory Metric
open scoped ContDiff
namespace GsqgSingular.Causal.Observed
open PV GlobalEnergy Scales
variable {r δ R h A U b β ε : ℝ} {q f : Field} {j : ℕ}

theorem derivative_of_steps (hδ : 0 < δ) (hU : 0 ≤ U)
    (h : ∀ i x, |step δ i f x| ≤ U) (x : Point) :
    δ * ‖fderiv ℝ f x‖ ≤ 2 * U := by
  have hb (i) (y) : δ * |fderiv ℝ f y (axis i)| ≤ U := by
    simpa only [step_apply,abs_mul,abs_of_pos hδ] using h i y
  exact (le_div_iff₀' hδ).mp (fderiv_scale hδ hU (hb false) (hb true) x)

theorem derivative_of_jets (hδ : 0 < δ) (hU : 0 ≤ U)
    (h : SupBound δ 4 q U) (x : Point) :
    δ * ‖fderiv ℝ q x‖ ≤ 2 * U :=
  derivative_of_steps hδ hU (fun i => h [i] (by simp)) x

theorem hessian_of_jets (hδ : 0 < δ) (hU : 0 ≤ U) (hq : ContDiff ℝ ∞ q)
    (h : SupBound δ 4 q U) (x : Point) :
    δ^2 * ‖fderiv ℝ (fderiv ℝ q) x‖ ≤ 4 * U := by
  have hder := (hq.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  rw [← le_div_iff₀' (sq_pos_of_pos hδ)]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let D := fderiv ℝ (fderiv ℝ q) x v
  have hi (i : Bool) : |D (axis i)| ≤ 2 * U / δ^2 := by
    have hd := derivative_of_steps (f := step δ i q) hδ hU (fun l => h [l,i] (by simp)) x
    have he : fderiv ℝ (step δ i q) x v = δ * D (axis i) := by
      unfold step
      rw [fderiv_clm_apply hder (differentiableAt_const (c := δ • axis i))]
      simp [D]
    have hl := (fderiv ℝ (step δ i q) x).le_opNorm v
    rw [hv,mul_one,Real.norm_eq_abs,he,abs_mul,abs_of_pos hδ] at hl
    rw [le_div_iff₀' (sq_pos_of_pos hδ),sq,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hl hδ.le).trans hd
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  change ‖D z‖ ≤ _
  rw [EnergyUnique.gradient_components,Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have hx : |z.1| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le z
  have hy : |z.2| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le z
  exact (add_le_add (mul_le_mul hx (hi false) (abs_nonneg _) (norm_nonneg _))
    (mul_le_mul hy (hi true) (abs_nonneg _) (norm_nonneg _))).trans_eq (by ring)

theorem graded_of_local_l2 (hδ : 0 < δ) (hA : 1 ≤ A) (hβ : 0 ≤ β)
    (hR : 6 * (4 * Q b j ^ β) ≤ R) (hε : 0 ≤ ε) (he' : ε ≤ ((4 * Q b j ^ β)⁻¹)^3)
    (hq : ContDiff ℝ ∞ q) (hf : Differentiable ℝ f)
    (hq' : SupBound δ 4 q (Q b j ^ β)) (hf' : ∀ y, δ * ‖fderiv ℝ f y‖ ≤ A)
    (he : (∫ y in core (R * δ), (q y - f y)^2) ≤ (δ * ε)^2) (x : Point) :
    δ * ‖fderiv ℝ q x‖ ≤ (3*A+5) * (1 + radius x / δ) := by
  let U := 4 * Q b j ^ β
  have hu : 1 ≤ U := by unfold U; linarith only [Real.one_le_rpow (one_le_Q b j) hβ]
  have hp := zero_lt_one.trans_le hu
  have hpos := Real.rpow_nonneg (Q_pos b j).le β
  have hglobal (x) : δ * ‖fderiv ℝ q x‖ ≤ U :=
    (derivative_of_jets hδ hpos hq' x).trans (by unfold U; linarith only [hpos])
  refine graded_of_inner hδ (by linarith only [hA] : 1 ≤ 3*A+5) hp.le ?_ hglobal x
  intro y hy
  exact interpolation_one hδ (inv_pos.mpr hp) (inv_le_one_of_one_le₀ hu) hA
    (mul_inv_cancel₀ hp.ne') hR hq hf hglobal hf' (hessian_of_jets hδ hpos hq hq')
    (he.trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left he' hδ.le) 2)) y hy

end GsqgSingular.Causal.Observed
