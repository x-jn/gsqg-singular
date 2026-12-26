/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepParity

@[expose] public section

/-!
# Subtraction and symmetry for the moving terminal selection

The normal, its ending time, and the coefficient field stay fixed
when the source is subtracted. The scalar correction at the initial
time is computed directly from the zero-data Duhamel integral.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set MeasureTheory Propagator Hyperplane
open Band (Profile Scales)
open scoped RealInnerProductSpace

section Trace

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b t : ℝ} {A : ℝ → E →L[ℝ] E} {F G D : ℝ → E}

theorem zero_data_sub (hA : ContinuousOn A (Icc a b))
    (hF : IntervalIntegrable F volume a b) (hG : IntervalIntegrable G volume a b)
    (hD : IntervalIntegrable D volume a b) (ht : t ∈ Icc a b)
    (he : ∀ r, D r = F r - G r) :
    solveInt hA hD a 0 t = solveInt hA hF a 0 t - solveInt hA hG a 0 t := by
  have hs := left_mem_Icc.mpr (ht.1.trans ht.2)
  have hsub := uIcc_subset_uIcc_left (Icc_subset_uIcc ht)
  rw [solveInt_duhamel hA hD hs 0 ht,solveInt_duhamel hA hF hs 0 ht,
    solveInt_duhamel hA hG hs 0 ht]
  simp only [map_zero,zero_add]
  rw [← intervalIntegral.integral_sub ((duhamel_integrable hA ht hF).mono_set hsub)
    ((duhamel_integrable hA ht hG).mono_set hsub)]
  apply intervalIntegral.integral_congr
  intro r _
  simp only [he,map_sub]

theorem trace_start_sub (hA : ContinuousOn A (Icc a b))
    (hF : IntervalIntegrable F volume a b) (hG : IntervalIntegrable G volume a b)
    (hD : IntervalIntegrable D volume a b) (ht : t ∈ Icc a b)
    (he : ∀ r, D r = F r - G r)
    (ι : E →L[ℝ] H) (R : E →L[ℝ] E) (J : H →L[ℝ] H) (y : E) :
    tracePath hA hD ι R J a t y 0 a =
      tracePath hA hF ι R J a t y 0 a - tracePath hA hG ι R J a t y 0 a := by
  have hs := left_mem_Icc.mpr (ht.1.trans ht.2)
  rw [tracePath_start hA hD ι R J hs,tracePath_start hA hF ι R J hs,
    tracePath_start hA hG ι R J hs]
  unfold traceInitial
  rw [zero_data_sub hA hF hG hD ht he,map_sub,inner_sub_right,← sub_smul]
  congr 1
  ring

end Trace

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {q R ε a δ k e L μ f η r₀ : ℝ}
    (σ : Scales q R ε) (p : Profile ε ν)
    {w : Schedule a 0 δ} {U : Graph ν →L[ℝ] Graph ν} {Y : Graph ν}
    (v : Window ν q R L μ f k η r₀ e w U Y)
    {N G D : ℝ → FullGraph ν}

theorem moving_initial_part (d : Side) (hN : IntervalIntegrable N volume a 0) :
    d.proj ((graphEquiv σ p).symm (v.fullPath σ p hN a)) =
      v.path σ p (scaled_integrable w k (v.join.1.trans v.join.2)
        (part_integrable σ p d hN)) a :=
  low_parts σ p v d hN (left_mem_Icc.mpr (v.join.1.trans v.join.2))

theorem moving_initial_sub (hN : IntervalIntegrable N volume a 0)
    (hG : IntervalIntegrable G volume a 0) (hD : IntervalIntegrable D volume a 0)
    (he : ∀ r, D r = N r - G r) :
    v.fullPath σ p hD a = v.fullPath σ p hN a - v.fullPath σ p hG a := by
  let S := w.evolution σ p v.freq.1.le
  have ha := v.join.1.trans v.join.2
  have hd (d : Side) :
      d.proj ((graphEquiv σ p).symm (v.fullPath σ p hD a)) =
        d.proj ((graphEquiv σ p).symm (v.fullPath σ p hN a - v.fullPath σ p hG a)) := by
    rw [map_sub,map_sub,moving_initial_part σ p v d hD,
      moving_initial_part σ p v d hN,moving_initial_part σ p v d hG]
    exact trace_start_sub S.contA (scaled_integrable w k ha (part_integrable σ p d hN))
      (scaled_integrable w k ha (part_integrable σ p d hG))
      (scaled_integrable w k ha (part_integrable σ p d hD)) v.ending_mem
      (by intro r; simp only [part,he,smul_sub,map_sub])
      (ContinuousLinearMap.id ℝ _) S.J.op S.J.op Y
  apply (graphEquiv σ p).symm.injective
  exact congrArg (WithLp.toLp 2) (Prod.ext (hd .first) (hd .second))

theorem moving_initial_odd (hN : IntervalIntegrable N volume a 0)
    (h : ∀ r, OddGraph (Complex.I • N r)) : OddGraph (v.fullPath σ p hN a) := by
  let S := w.evolution σ p v.freq.1.le
  have ha := v.join.1.trans v.join.2
  have hF := scaled_integrable w k ha (part_integrable σ p .second hN)
  have h₀ (r : ℝ) : (w.lam r*k) • part σ p .second N r = 0 := by
    rw [part_second_zero σ p h,smul_zero]
  have hD := trace_start_sub S.contA hF hF hF v.ending_mem
    (by intro r; rw [sub_self]; exact h₀ r)
    (ContinuousLinearMap.id ℝ _) S.J.op S.J.op Y
  rw [sub_self] at hD
  apply (oddGraph_iff σ p _).mpr
  exact (moving_initial_part σ p v .second hN).trans hD

end GsqgSingular.WeightedStep
