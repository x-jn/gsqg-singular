/- Jianuo Xu, 2026. CC BY 4.0. Adapted from x-jn/gsqg-blowup,
   Gsqg/ShearRegularity.lean, commit 5315524442723829cee65b04dccfa85617ac1f0a. -/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Regularity of the coefficients in Lemma 5.2(iii)

The physical shear b₀ is Lipschitz. Its time derivative is only controlled
almost everywhere. After the change of time we use absolute continuity to
deduce pointwise monotonicity of B from the almost-everywhere estimate.
-/

namespace GsqgSingular.ShearRegularity

open Set MeasureTheory
open scoped NNReal

/-- A derivative bound on the closed time interval gives a Lipschitz
constant without requiring a differentiable extension across endpoints. -/
theorem lipschitz_of_deriv_bound {f d : ℝ → ℝ} {a T M : ℝ}
    (hd : ∀ s ∈ Icc a T, HasDerivWithinAt f (d s) (Icc a T) s)
    (hb : ∀ s ∈ Icc a T, |d s| ≤ M) :
    ∃ K : ℝ≥0, LipschitzOnWith K f (Icc a T) := by
  refine ⟨M.toNNReal, LipschitzOnWith.of_dist_le' ?_⟩
  intro x hx y hy
  rw [dist_eq_norm, dist_eq_norm]
  exact (convex_Icc a T).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun s hs => by rw [Real.norm_eq_abs]; exact hb s hs) hy hx

/-- Quotient on the compact physical interval. The minimum is taken for
the actual speed, so no global lower bound on speeds of all strips enters
the qualitative Lipschitz assertion. -/
theorem quotient_lipschitz {B V : ℝ≥0} {a T : ℝ} {b v : ℝ → ℝ}
    (hle : a ≤ T) (hb : LipschitzOnWith B b (Icc a T))
    (hv : LipschitzOnWith V v (Icc a T)) (hvp : ∀ t ∈ Icc a T, 0 < v t) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun t => b t / v t) (Icc a T) := by
  obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hle) hv.continuousOn
  obtain ⟨w, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hle) hb.continuousOn.abs
  have hm := hvp u hu
  refine ⟨Real.toNNReal ((B:ℝ) / v u + |b w| * (V:ℝ) / v u ^ 2), LipschitzOnWith.of_dist_le' ?_⟩
  intro x hx y hy
  have hx' := hvp x hx
  have hy' := hvp y hy
  have hb' := hb.dist_le_mul x hx y hy
  have hv' := hv.dist_le_mul y hy x hx
  rw [dist_comm y x] at hv'
  rw [Real.dist_eq] at hb' hv'
  have heq : b x / v x - b y / v y =
      (b x - b y) / v x + b y * (v y - v x) / (v x * v y) := by
    field_simp
    ring
  rw [Real.dist_eq, heq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_div, abs_of_pos hx', abs_of_pos (mul_pos hx' hy'), abs_mul]
  calc
    _ ≤ (B:ℝ) * dist x y / v u + |b w| * ((V:ℝ) * dist x y) / v u ^ 2 :=
      add_le_add (div_le_div₀ (by positivity) hb' hm (hmin hx))
        (div_le_div₀ (by positivity) (mul_le_mul (hmax hy) hv' (abs_nonneg _) (abs_nonneg _))
          (by positivity) (by rw [sq]; exact mul_le_mul (hmin hx) (hmin hy) hm.le hx'.le))
    _ = _ := by ring

/-- Recover the integrated slope on every subinterval, including boundary
points. Dropping the two endpoints only inside the integral is legitimate
for Lebesgue measure. -/
theorem increment_of_ae {a T M x y : ℝ} {f : ℝ → ℝ} {K : ℝ≥0}
    (hf : LipschitzOnWith K f (Icc a T))
    (hd : ∀ᵐ s ∂volume, s ∈ Icc a T → ∃ d : ℝ,
      HasDerivWithinAt f d (Icc a T) s ∧ d ≤ M)
    (hx : x ∈ Icc a T) (hy : y ∈ Icc a T) (hxy : x ≤ y) :
    f y - f x ≤ M * (y - x) := by
  have hsub : uIcc x y ⊆ Icc a T := by
    rw [uIcc_of_le hxy]
    exact Icc_subset_Icc hx.1 hy.2
  have hac := (hf.mono hsub).absolutelyContinuousOnInterval
  have hineq : deriv f ≤ᵐ[volume.restrict (Icc x y)] fun _ => M := by
    filter_upwards [ae_restrict_of_ae hd, ae_restrict_mem measurableSet_Icc,
      Measure.ae_ne _ a, Measure.ae_ne _ T] with s hs hs' hsa hsT
    have hmem : s ∈ Icc a T := Icc_subset_Icc hx.1 hy.2 hs'
    obtain ⟨d, hderiv, hdle⟩ := hs hmem
    have hn := Icc_mem_nhds (lt_of_le_of_ne hmem.1 (Ne.symm hsa)) (lt_of_le_of_ne hmem.2 hsT)
    exact (hderiv.hasDerivAt hn).deriv.trans_le hdle
  rw [← hac.integral_deriv_eq_sub]
  convert intervalIntegral.integral_mono_ae_restrict hxy hac.intervalIntegrable_deriv
    intervalIntegrable_const hineq using 1
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- The antitonicity required in (Λ1). -/
theorem antitone_of_ae {a T : ℝ} {f : ℝ → ℝ} {K : ℝ≥0}
    (hf : LipschitzOnWith K f (Icc a T))
    (hd : ∀ᵐ s ∂volume, s ∈ Icc a T → ∃ d : ℝ,
      HasDerivWithinAt f d (Icc a T) s ∧ d ≤ 0) :
    AntitoneOn f (Icc a T) := by
  intro x hx y hy hxy
  have h := increment_of_ae hf hd hx hy hxy
  simpa only [zero_mul, sub_nonpos] using h

end GsqgSingular.ShearRegularity
