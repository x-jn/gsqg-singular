/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.MonotoneBandCutoff

@[expose] public section

/-!
# Quantitative slope bounds for the cutoff curve

The cutoff is uniformly nondegenerate in the coordinate k^q. Passing
the finite increment estimates in that coordinate to the limit gives
two-sided derivative bounds with explicit constants. Since q < 1, the
cutoff has zero derivative at the shear at which the band disappears.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology
namespace GsqgSingular.Band

variable {q R ε B b : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

private theorem criticalSlope_power (s : Scales q R ε) (p : Profile ε ν)
    (hB : B ∈ Ico 0 (Bstar ν q)) :
    3/4 ≤ 2 * L q 1 0 * -(criticalSlope s p B * q * kc ν q B ^ (q-1)) ∧
    slope q R * -(criticalSlope s p B * q * kc ν q B ^ (q-1)) ≤ 5/4 := by
  have hd := (kc_hasDerivWithinAt s p hB).rpow_const
    (p := q) (Or.inl (kc_pos s p hB.1 hB.2).ne')
  have hl : Ioi B ⊆ Ici (0:ℝ) \ {B} :=
    fun b hb => ⟨hB.1.trans (mem_Ioi.mp hb).le,(mem_Ioi.mp hb).ne'⟩
  have ht := ((hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono B hl)).neg
  constructor
  · refine ge_of_tendsto (ht.const_mul (2 * L q 1 0)) ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hB.2)]
      with b hb hb'
    have h := (kc_difference s p hB.1 (mem_Ioi.mp hb).le (mem_Iio.mp hb').le).1
    rw [slope_def_field,← neg_div,neg_sub,mul_div_assoc',le_div_iff₀
      (sub_pos.mpr (mem_Ioi.mp hb))]
    exact h
  · refine le_of_tendsto (ht.const_mul (slope q R)) ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hB.2)]
      with b hb hb'
    have h := (kc_difference s p hB.1 (mem_Ioi.mp hb).le (mem_Iio.mp hb').le).2
    rw [slope_def_field,← neg_div,neg_sub,mul_div_assoc',div_le_iff₀
      (sub_pos.mpr (mem_Ioi.mp hb))]
    exact h

/-- The derivative vanishes at the rate k^(1-q), with constants
depending on q and the fixed upper frequency R only. -/
theorem criticalSlope_bounds (s : Scales q R ε) (p : Profile ε ν)
    (hB : B ∈ Ico 0 (Bstar ν q)) :
    3/4 / (2 * L q 1 0 * q) * kc ν q B ^ (1-q) ≤ -criticalSlope s p B ∧
    -criticalSlope s p B ≤ 5/4 / (slope q R * q) * kc ν q B ^ (1-q) := by
  obtain ⟨hl,hu⟩ := criticalSlope_power s p hB
  have hk := kc_pos s p hB.1 hB.2
  have he : kc ν q B ^ (q-1) * kc ν q B ^ (1-q) = 1 := by
    rw [← rpow_add hk]
    simp
  have hn := rpow_nonneg hk.le (1-q)
  have hq := s.exponent.1
  have hL := L_pos s.exponent zero_lt_one 0
  have hs := slope_pos s.exponent R
  constructor
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_right hl hn
    rw [mul_assoc (2*L q 1 0),neg_mul,mul_assoc (criticalSlope s p B * q),
      he,mul_one] at h
    linarith only [h]
  · rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_right hu hn
    rw [mul_assoc (slope q R),neg_mul,mul_assoc (criticalSlope s p B * q),
      he,mul_one] at h
    linarith only [h]

theorem kc_derivWithin_bounds (s : Scales q R ε) (p : Profile ε ν)
    (hB : B ∈ Ico 0 (Bstar ν q)) :
    3/4 / (2 * L q 1 0 * q) * kc ν q B ^ (1-q) ≤ -derivWithin (kc ν q) (Ici 0) B ∧
    -derivWithin (kc ν q) (Ici 0) B ≤ 5/4 / (slope q R * q) * kc ν q B ^ (1-q) := by
  rw [(kc_hasDerivWithinAt s p hB).derivWithin (uniqueDiffOn_Ici 0 B hB.1)]
  exact criticalSlope_bounds s p hB

theorem kc_hasDerivAt_Bstar (s : Scales q R ε) (p : Profile ε ν) :
    HasDerivAt (kc ν q) 0 (Bstar ν q) := by
  have hB := Bstar_pos s p
  have hz := kc_zero s p (le_refl (Bstar ν q))
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · have hk : Tendsto (kc ν q) (𝓝[<] (Bstar ν q)) (𝓝 0) := by
      have ht := (kc_continuous s p (Bstar ν q) ⟨hB.le,le_rfl⟩).tendsto.mono_left
        (nhdsWithin_le_of_mem (Icc_mem_nhdsLT hB))
      rwa [hz] at ht
    have ht : Tendsto (fun b => 5/4 / slope q R * kc ν q b ^ (1-q)) (𝓝[<] (Bstar ν q))
        (𝓝 0) := by
      have hq := sub_pos.mpr s.exponent.2
      simpa only [zero_rpow hq.ne',mul_zero] using
        (hk.rpow_const (Or.inr hq.le)).const_mul (5/4 / slope q R)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
    filter_upwards [Ico_mem_nhdsLT hB] with b hb
    have hp := kc_pos s p hb.1 hb.2
    have hl := sub_pos.mpr hb.2
    have hs := slope_pos s.exponent R
    have hu := (kc_power s p (show b ∈ Icc 0 (Bstar ν q) from ⟨hb.1,hb.2.le⟩)).2
    have h := mul_le_mul_of_nonneg_right hu (rpow_nonneg hp.le (1-q))
    rw [mul_assoc (slope q R),← rpow_add hp,show q + (1-q) = 1 by ring, rpow_one] at h
    rw [slope_def_field,hz,sub_zero,Real.norm_eq_abs,abs_div,abs_of_pos hp,abs_sub_comm,
      abs_of_pos hl,div_le_iff₀ hl,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hs]
    linarith only [h]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    rw [slope_def_field,hz,kc_zero s p (mem_Ioi.mp hb).le,sub_zero,zero_div]

theorem kc_hasDerivAt_zero_of_ge (s : Scales q R ε) (p : Profile ε ν)
    (hb : Bstar ν q ≤ b) : HasDerivAt (kc ν q) 0 b := by
  obtain rfl | hl := hb.eq_or_lt
  · exact kc_hasDerivAt_Bstar s p
  refine (hasDerivAt_const b (0:ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hl] with r hr
  exact kc_zero s p (mem_Ioi.mp hr).le

theorem kc_differentiableOn_nonneg (s : Scales q R ε) (p : Profile ε ν) :
    DifferentiableOn ℝ (kc ν q) (Ici 0) := by
  intro b hb
  rcases lt_or_ge b (Bstar ν q) with h|h
  · exact (kc_hasDerivWithinAt s p ⟨hb,h⟩).differentiableWithinAt
  · exact (kc_hasDerivAt_zero_of_ge s p h).differentiableAt.differentiableWithinAt

end GsqgSingular.Band
