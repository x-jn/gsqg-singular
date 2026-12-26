/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PVCommutator

@[expose] public section

/-!
# Joint parameter dependence of the exterior operator

Only local positivity of the physical cutoff scale is required. The
bounds on the integrand use the undifferentiated scalar.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology
namespace GsqgSingular.OldField
open Synthesis PV
open PV.Convolution (correction correction_integrable correction_zero correction_derivative
  exteriorVelocity mask square square_smooth localized component)

variable {P : Type*} [TopologicalSpace P]
  {α A : ℝ} {d : P → ℝ} {O : P → Point →L[ℝ] Point} {f : P → Field} {x : P → Point}

theorem continuous_correction (hd : Continuous d) (hd' : ∀ p, 0 < d p)
    (hO : Continuous O) (α : ℝ) (i : Bool) (z : Point) :
    Continuous fun p => correction α 1 (d p) (O p) i z := by
  let L (p) : Point →L[ℝ] Point := (d p)⁻¹ • O p
  have hL : Continuous L := (hd.inv₀ (fun p => (hd' p).ne')).smul hO
  have hM : Continuous (fun p => mask (d p) (O p) z) :=
    square_smooth.continuous.comp (hL.clm_apply continuous_const)
  have hD (v : Point) : Continuous (fun p => fderiv ℝ (mask (d p) (O p)) z v) := by
    have hh (p) : fderiv ℝ (mask (d p) (O p)) z v = fderiv ℝ square (L p z) (L p v) := by
      have hg := ((square_smooth.differentiable (by simp) (L p z)).hasFDerivAt.comp z
        (L p).hasFDerivAt).fderiv
      change fderiv ℝ (square ∘ L p) z v = _
      rw [hg,ContinuousLinearMap.comp_apply]
    simp_rw [hh]
    exact ((square_smooth.fderiv_right (m := ∞) (by simp)).continuous.comp
      (hL.clm_apply continuous_const)).clm_apply (hL.clm_apply continuous_const)
  have hG : Continuous (fun p => rotatedGradient (mask (d p) (O p)) z) :=
    (hD (0,1)).neg.prodMk (hD (1,0))
  have hK : Continuous (fun p => localized α (mask (d p) (O p)) z) :=
    (hM.smul (continuous_const (y := kernel α z))).sub
      ((continuous_const (y := radius z ^ (-α) / α)).smul hG)
  have hC : Continuous fun p => component i (localized α (mask (d p) (O p)) z) := by
    cases i
    · exact hK.fst
    · exact hK.snd
  exact (continuous_const (y := PV.Convolution.scaled α 1 1 i z)).sub
    ((continuous_const (y := (1:ℝ)^(α-1) * PV.coefficient α)).mul hC)

theorem continuous_exterior [FirstCountableTopology P]
    (ha : 1 < α) (hb : α < 2) (hd : Continuous d) (hd' : ∀ p, 0 < d p)
    (hO : Continuous O) (hr : ∀ p z, radius (O p z) = radius z)
    (hf : Continuous fun y : P × Point => f y.1 y.2) (hA : ∀ p z, |f p z| ≤ A)
    (hx : Continuous x) :
    Continuous (fun p => exteriorVelocity α (d p) (O p) (f p) (x p)) := by
  obtain ⟨B,hB,hk⟩ := correction_derivative ha 0
  have hc (i : Bool) : Continuous fun p =>
      ∫ z : Point, correction α 1 (d p) (O p) i z * f p (x p - z) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    let R := d p / 8
    have hR : 0 < R := div_pos (hd' p) (by norm_num)
    have hi : IntegrableOn (fun z => B * radius z ^ (-1-α) * A) (exterior R) :=
      ((far_integrable ha hR).const_mul B).mul_const A
    refine continuousAt_of_dominated
      (F := fun q z => correction α 1 (d q) (O q) i z * f q (x q-z)) ?_ ?_
      (hi.integrable_indicator (exterior_measurable R)) ?_
    · exact Eventually.of_forall fun q =>
        (correction_integrable ha hb zero_lt_one (hd' q) (hr q) i).1.aestronglyMeasurable.mul
          (hf.comp ((continuous_const (y := q)).prodMk ((continuous_const (y := x q)).sub continuous_id))).aestronglyMeasurable
    · have hs : 2*R < d p := by unfold R; linarith [hd' p]
      filter_upwards [(hd.tendsto p).eventually (lt_mem_nhds hs)] with q hq
      refine Eventually.of_forall fun z => ?_
      by_cases hz : z ∈ exterior R
      · rw [indicator_of_mem hz,norm_mul,Real.norm_eq_abs (f q _)]
        have h := hk _ (hd' q) _ (hr q) i z (hR.trans hz)
        rw [norm_iteratedFDeriv_zero,Nat.cast_zero,add_zero] at h
        exact mul_le_mul h (hA q _) (abs_nonneg _) ((norm_nonneg _).trans h)
      · have hz' : radius z ≤ R := le_of_not_gt hz
        rw [indicator_of_notMem hz,correction_zero α 1 (hd' q) (hr q) i
          (by linarith : radius z < d q/2),zero_mul,norm_zero]
    · exact Eventually.of_forall fun z =>
        ((continuous_correction hd hd' hO α i z).mul
          (hf.comp (continuous_id.prodMk (hx.sub (continuous_const (y := z)))))).continuousAt
  exact (hc false).prodMk (hc true)

end GsqgSingular.OldField
end
