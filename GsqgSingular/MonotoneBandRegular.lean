/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.MonotoneBandCurve
public import GsqgSingular.MonotoneBandAnalytic
public import GsqgSingular.MonotoneBandSimple
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

/-!
# Analyticity of the active cutoff and regularity at the endpoint

The critical operator has a rank-one gap. The simple-kernel argument
applies to its analytic dependence on frequency and its affine
dependence on shear. The two-sided derivative estimates persist through
the endpoint, where the active band has collapsed.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace Topology
namespace GsqgSingular.Band

variable {q R ε B : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem critical_analyticWithinAt (s : Scales q R ε) (p : Profile ε ν)
    (hB : B ∈ Ico 0 (Bstar ν q)) :
    AnalyticWithinAt ℝ (kc ν q) (Ici 0) B ∧
    AnalyticWithinAt ℝ (criticalVector s p) (Ici 0) B := by
  have hB' : B ∈ Icc 0 (Bstar ν q) := ⟨hB.1,hB.2.le⟩
  let A (k : ℝ) := formOp s p k 0 2
  let Y := shearOp s p
  let V := criticalVector s p
  have he (b : ℝ) : A (kc ν q b) + b • Y = formOp s p (kc ν q b) b 2 :=
    (formOp_shear s p _ _ _).symm
  have hzero (b : ℝ) (hb : b ∈ Icc 0 (Bstar ν q)) :
      ⟪e ν,V b⟫_ℝ = 1 ∧ (A (kc ν q b) + b • Y) (V b) = 0 := by
    rw [he]
    exact criticalVector_spec s p hb
  have hortho (x : Space ν) : ⟪V B,(A (kc ν q B) + B • Y) x⟫_ℝ = 0 := by
    rw [he]
    have hs : ⟪formOp s p (kc ν q B) B 2 (V B),x⟫_ℝ =
        ⟪V B,formOp s p (kc ν q B) B 2 x⟫_ℝ := formOp_symmetric s p _ _ _ _ _
    rw [← hs]
    unfold V
    rw [(criticalVector_spec s p hB').2,inner_zero_left]
  have hgap (x : Space ν) : gap q R / 2 * ‖x‖ ^ 2 ≤
      ⟪x,(A (kc ν q B) + B • Y) x⟫_ℝ + gap q R * ⟪e ν,x⟫_ℝ ^ 2 := by
    rw [he,formOp_self]
    have h := D_rank s p ⟨kc_nonneg ν q B,(kc_lt s p hB.1).le⟩ (shear_range s p hB') x
    rw [kc_root s p hB',zero_mul,sub_zero] at h
    exact h
  have hA : AnalyticAt ℝ A (kc ν q B) :=
    formOp_analyticAt s p ⟨by norm_num,le_rfl⟩ (kc_pos s p hB.1 hB.2) 0
  have ha := analytic_simple_curve hB' (kc_continuous s p B hB')
    (criticalVector_continuous s p B hB') hA hzero hortho
    (criticalSpeed_pos s p hB) s.gap_pos (half_pos s.gap_pos) hgap
  have hmem : Icc 0 (Bstar ν q) ∈ 𝓝[Ici 0] B := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hB.2)]
      with b hb hb'
    exact ⟨hb,(mem_Iio.mp hb').le⟩
  exact ⟨ha.1.mono_of_mem_nhdsWithin hmem,ha.2.mono_of_mem_nhdsWithin hmem⟩

theorem kc_analyticOn (s : Scales q R ε) (p : Profile ε ν) :
    AnalyticOn ℝ (kc ν q) (Ico 0 (Bstar ν q)) :=
  fun _ hB => (critical_analyticWithinAt s p hB).1.mono Ico_subset_Ici_self

theorem criticalVector_analyticOn (s : Scales q R ε) (p : Profile ε ν) :
    AnalyticOn ℝ (criticalVector s p) (Ico 0 (Bstar ν q)) :=
  fun _ hB => (critical_analyticWithinAt s p hB).2.mono Ico_subset_Ici_self

theorem kc_analyticAt (s : Scales q R ε) (p : Profile ε ν)
    (hB : B ∈ Ioo 0 (Bstar ν q)) : AnalyticAt ℝ (kc ν q) B :=
  isOpen_Ioo.analyticOn_iff_analyticOnNhd.mp
    ((kc_analyticOn s p).mono Ioo_subset_Ico_self) B hB

theorem criticalVector_analyticAt (s : Scales q R ε) (p : Profile ε ν)
    (hB : B ∈ Ioo 0 (Bstar ν q)) : AnalyticAt ℝ (criticalVector s p) B :=
  isOpen_Ioo.analyticOn_iff_analyticOnNhd.mp
    ((criticalVector_analyticOn s p).mono Ioo_subset_Ico_self) B hB

theorem kc_derivWithin_bounds_nonneg (s : Scales q R ε) (p : Profile ε ν) (hB : 0 ≤ B) :
    3/4 / (2 * L q 1 0 * q) * kc ν q B ^ (1-q) ≤ -derivWithin (kc ν q) (Ici 0) B ∧
    -derivWithin (kc ν q) (Ici 0) B ≤ 5/4 / (slope q R * q) * kc ν q B ^ (1-q) := by
  rcases lt_or_ge B (Bstar ν q) with h|h
  · exact kc_derivWithin_bounds s p ⟨hB,h⟩
  rw [(kc_hasDerivAt_zero_of_ge s p h).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Ici 0 B hB),kc_zero s p h,zero_rpow (sub_pos.mpr s.exponent.2).ne']
  simp

theorem kc_contDiffOn (s : Scales q R ε) (p : Profile ε ν) :
    ContDiffOn ℝ 1 (kc ν q) (Ici 0) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
  refine ⟨kc_differentiableOn_nonneg s p,fun B hB => ?_⟩
  rcases lt_or_ge B (Bstar ν q) with h|h
  · have ha : ContDiffWithinAt ℝ 1 (kc ν q) (Ici 0) B :=
      (critical_analyticWithinAt s p ⟨hB,h⟩).1.contDiffWithinAt
    exact (ha.derivWithin (m := 0) (uniqueDiffOn_Ici 0) le_rfl hB).continuousWithinAt
  have hd := kc_hasDerivAt_zero_of_ge s p h
  have ht := hd.continuousAt.continuousWithinAt (s := Ici (0:ℝ))
  have hq := sub_pos.mpr s.exponent.2
  have hu : Tendsto (fun b => 5/4 / (slope q R * q) * kc ν q b ^ (1-q))
      (𝓝[Ici 0] B) (𝓝 0) := by
    simpa only [kc_zero s p h,zero_rpow hq.ne',mul_zero] using
      (ht.tendsto.rpow_const (Or.inr hq.le)).const_mul (5/4 / (slope q R * q))
  change Tendsto _ _ (𝓝 (derivWithin (kc ν q) (Ici 0) B))
  rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 B hB),
    tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hu
  filter_upwards [self_mem_nhdsWithin] with b hb
  obtain ⟨hl,hi⟩ := kc_derivWithin_bounds_nonneg s p (mem_Ici.mp hb)
  have hn : 0 ≤ -derivWithin (kc ν q) (Ici 0) b :=
    le_trans (mul_nonneg (div_nonneg (by norm_num)
      (mul_nonneg (mul_nonneg (by norm_num) (L_nonneg s.exponent 1 0)) s.exponent.1.le))
      (rpow_nonneg (kc_nonneg _ _ _) _)) hl
  rw [Real.norm_eq_abs,abs_of_nonpos (neg_nonneg.mp hn)]
  exact hi

end GsqgSingular.Band
