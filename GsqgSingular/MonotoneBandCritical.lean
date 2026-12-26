/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.MonotoneBandPositive
public import GsqgSingular.BandMinimum

@[expose] public section

/-!
# The critical null vector and the shear derivative of the cutoff

At each cutoff, the first block has a one-dimensional nullspace. Fix the
mean of its generator to be one. The variance gap controls the difference
of two such vectors. Testing the two nullspace equations against one
another then determines a scalar secant of the cutoff.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace Topology
namespace GsqgSingular.Band

variable {q R ε B b : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem critical_minimum (s : Scales q R ε) (p : Profile ε ν)
    (hb : b ∈ Icc 0 (Bstar ν q)) :
    ∃ v : Space ν, ⟪e ν,v⟫_ℝ = 1 ∧ formOp s p (kc ν q b) b 2 v = 0 := by
  obtain ⟨v,hv,he,_⟩ := minimum s p ⟨kc_nonneg ν q b, (kc_lt s p hb.1).le⟩
    (shear_range s p hb)
  refine ⟨v,hv,ext_inner_right ℝ fun w => ?_⟩
  rw [formOp_inner, he, kc_root s p hb, zero_mul, inner_zero_left]

/-- Mean-normalized null vector on [0,Bstar], extended by zero off this interval. -/
def criticalVector (s : Scales q R ε) (p : Profile ε ν) (b : ℝ) : Space ν := by
  classical
  exact if hb : b ∈ Icc 0 (Bstar ν q) then (critical_minimum s p hb).choose else 0

theorem criticalVector_spec (s : Scales q R ε) (p : Profile ε ν)
    (hb : b ∈ Icc 0 (Bstar ν q)) :
    ⟪e ν,criticalVector s p b⟫_ℝ = 1 ∧
      formOp s p (kc ν q b) b 2 (criticalVector s p b) = 0 := by
  classical
  rw [criticalVector, dite_eq_left hb]
  exact (critical_minimum s p hb).choose_spec

theorem criticalVector_ne (s : Scales q R ε) (p : Profile ε ν)
    (hb : b ∈ Icc 0 (Bstar ν q)) : criticalVector s p b ≠ 0 := by
  intro hn
  have h := (criticalVector_spec s p hb).1
  rw [hn,inner_zero_right] at h
  exact zero_ne_one h

private theorem critical_gap (s : Scales q R ε) (p : Profile ε ν)
    (hb : b ∈ Icc 0 (Bstar ν q)) (x : Space ν) :
    gap q R / 2 * ‖x‖ ^ 2 ≤
      ⟪x,formOp s p (kc ν q b) b 2 x⟫_ℝ + gap q R * ⟪e ν,x⟫_ℝ ^ 2 := by
  have h := D_rank s p ⟨kc_nonneg ν q b, (kc_lt s p hb.1).le⟩ (shear_range s p hb) x
  rw [kc_root s p hb, zero_mul, sub_zero] at h
  rw [formOp_self]
  exact h

theorem criticalVector_norm_le (s : Scales q R ε) (p : Profile ε ν)
    (hb : b ∈ Icc 0 (Bstar ν q)) : ‖criticalVector s p b‖ ≤ 2 := by
  obtain ⟨hv,he⟩ := criticalVector_spec s p hb
  have h := critical_gap s p hb (criticalVector s p b)
  rw [he, hv, inner_zero_right, one_pow, mul_one, zero_add] at h
  have hu : ‖criticalVector s p b‖ ^ 2 ≤ 2 := by
    apply le_of_mul_le_mul_left _ s.gap_pos
    linarith only [h]
  nlinarith

theorem criticalVector_change_bound (s : Scales q R ε) (p : Profile ε ν)
    (hb : b ∈ Icc 0 (Bstar ν q)) (hB : B ∈ Icc 0 (Bstar ν q)) :
    ‖criticalVector s p b - criticalVector s p B‖ ≤
      4 / gap q R * ‖formOp s p (kc ν q b) b 2 - formOp s p (kc ν q B) B 2‖ := by
  let D (r : ℝ) := formOp s p (kc ν q r) r 2
  let v := criticalVector s p
  let w := v b - v B
  have hg := s.gap_pos
  obtain ⟨hv,he⟩ := criticalVector_spec s p hb
  obtain ⟨hv',he'⟩ := criticalVector_spec s p hB
  have hw : ⟪e ν,w⟫_ℝ = 0 := by
    unfold w v
    rw [inner_sub_right,hv,hv',sub_self]
  have hD : D B w = (D B - D b) (v b) := by
    change D B (v b - v B) = D B (v b) - D b (v b)
    rw [map_sub]
    unfold D v
    rw [he,he']
  have hu : gap q R / 2 * ‖w‖ ^ 2 ≤ ⟪w,D B w⟫_ℝ := by
    have h := critical_gap s p hB w
    rw [hw,zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at h
    exact h
  rw [hD] at hu
  have hm := hu.trans ((real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (((D B - D b).le_opNorm (v b)).trans
      (mul_le_mul_of_nonneg_left (criticalVector_norm_le s p hb) (norm_nonneg _)))
      (norm_nonneg _)))
  change ‖w‖ ≤ 4 / gap q R * ‖D b - D B‖
  rw [norm_sub_rev (D b) (D B), div_mul_eq_mul_div, le_div_iff₀ hg]
  obtain hz | hp := (norm_nonneg w).eq_or_lt
  · rw [← hz, zero_mul]
    positivity
  apply le_of_mul_le_mul_left _ hp
  linarith only [hm]

theorem criticalVector_continuous (s : Scales q R ε) (p : Profile ε ν) :
    ContinuousOn (criticalVector s p) (Icc 0 (Bstar ν q)) := by
  let D (r : ℝ) := formOp s p (kc ν q r) r 2
  have hc : ContinuousOn D (Icc 0 (Bstar ν q)) :=
    formOp_path s p ⟨by norm_num,le_rfl⟩ (fun _ _ => kc_nonneg _ _ _)
      (kc_continuous s p) continuousOn_id
  intro z hz
  have hd := tendsto_iff_norm_sub_tendsto_zero.mp (hc z hz)
  have ht : Tendsto (fun r => 4 / gap q R * ‖D r - D z‖) (𝓝[Icc 0 (Bstar ν q)] z) (𝓝 0) := by
    simpa only [mul_zero] using hd.const_mul (4 / gap q R)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht)
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact criticalVector_change_bound s p hb hz

end GsqgSingular.Band
