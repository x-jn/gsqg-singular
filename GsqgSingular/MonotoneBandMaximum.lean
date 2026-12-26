/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.MonotoneBandCommon
public import GsqgSingular.MonotoneBandRate
public import GsqgSingular.BandSigma

@[expose] public section

/-!
# Maximum growth at zero shear

The maximum over positive frequencies is attained inside the band.
A single test frequency works throughout every exponent interval
[q₀,1). Together with the upper estimate this shows that the maximum
vanishes linearly as the exponent tends to two.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology
namespace GsqgSingular.Band

variable {q₀ q R ε₀ ε k B c C δ : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem sigma_continuousOn_closed (s : Scales q R ε) (p : Profile ε ν) (hB : 0 ≤ B) :
    ContinuousOn (fun k => sigma ν q k B) (Icc 0 (kc ν q B)) := by
  intro k hk
  rcases hk.1.eq_or_lt with h|h
  · subst k
    have hu : Continuous (fun h : ℝ => h * √(4 * d q * Khi q h B)) := by
      unfold Khi
      fun_prop
    have hh : Tendsto (fun h : ℝ => h * √(4 * d q * Khi q h B))
        (𝓝[Icc 0 (kc ν q B)] 0) (𝓝 0) := by
      simpa only [zero_mul] using
        (hu.continuousWithinAt (x := 0) (s := Icc 0 (kc ν q B))).tendsto
    have ht : Tendsto (fun v => sigma ν q v B) (𝓝[Icc 0 (kc ν q B)] 0) (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ hh
      · filter_upwards [self_mem_nhdsWithin] with v hv
        exact sigma_nonneg ν q B hv.1
      filter_upwards [self_mem_nhdsWithin] with v hv
      rcases hv.1.eq_or_lt with he|hp
      · subst v
        simp [sigma]
      exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (tauSq_upper s p hp hB hv.2)) hp.le
    simpa only [ContinuousWithinAt,sigma,zero_mul] using ht
  have hc : ContinuousWithinAt (fun v => tauSq ν q v B) (Icc 0 (kc ν q B)) k := by
    refine ContinuousWithinAt.mono_of_mem_nhdsWithin (t := Ioc 0 (kc ν q B)) ?_ ?_
    · exact (tauSq_joint_continuousOn s p (k,B) ⟨h,hB,hk.2⟩).comp
        (f := fun v => (v,B)) (continuousWithinAt_id.prodMk continuousWithinAt_const)
        (fun _ hv => ⟨hv.1,hB,hv.2⟩)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)]
      with v hv hv'
    exact ⟨hv',hv.2⟩
  exact continuousWithinAt_id.mul hc.sqrt

theorem sigma_maximum_exists (s : Scales q R ε) (p : Profile ε ν)
    (hB : B ∈ Ico 0 (Bstar ν q)) :
    ∃ k ∈ Ioo 0 (kc ν q B), ∀ h : ℝ, 0 ≤ h → sigma ν q h B ≤ sigma ν q k B := by
  have hc := kc_pos s p hB.1 hB.2
  obtain ⟨k,hk,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hc.le)
    (sigma_continuousOn_closed s p hB.1)
  have hh := half_pos hc
  have hl := half_lt_self hc
  have hp : 0 < sigma ν q k B := (mul_pos hh (sqrt_pos.mpr
    (tauSq_band s p hh hB.1 hl).1)).trans_le (hm ⟨hh.le,hl.le⟩)
  have hk₁ : 0 < k := hk.1.lt_of_ne (by intro h; subst k; simp [sigma] at hp)
  have hk₂ : k < kc ν q B := hk.2.lt_of_ne (by
    intro he
    rw [sigma,tauSq_stable s p hk₁ hB.1 he.ge,sqrt_zero,mul_zero] at hp
    exact (lt_irrefl _) hp)
  refine ⟨k,⟨hk₁,hk₂⟩,fun h hh => ?_⟩
  rcases le_total h (kc ν q B) with hv|hv
  · exact hm ⟨hh,hv⟩
  rw [sigma,tauSq_stable s p (hc.trans_le hv) hB.1 hv,sqrt_zero,mul_zero]
  exact hp.le

theorem common_test_frequency (hq₀ : q₀ ∈ Ioo (0:ℝ) 1) (hC : 0 < C) :
    ∃ δ ∈ Ioc (0:ℝ) 1, ∀ q ∈ Ico q₀ 1, 2*C*δ^q ≤ 1/3 := by
  have ht : Tendsto (fun v : ℝ => 2*C*v^q₀) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun v : ℝ => 2*C*v^q₀) :=
      continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr hq₀.1.le)
    simpa only [zero_rpow hq₀.1.ne',mul_zero] using
      (h.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  obtain ⟨δ,hδ,hu⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)).and
    (ht.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/3)))).exists
  refine ⟨δ,⟨hδ.1,hδ.2.le⟩,fun q hq => ?_⟩
  exact (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge hδ.1 hδ.2.le hq.1)
    (mul_pos zero_lt_two hC).le).trans (mem_Iio.mp hu).le

theorem CommonScales.test_lower (w : CommonScales q₀ R ε₀ c C)
    (hq : q ∈ Ico q₀ 1) (hε : ε ∈ Ioc 0 ε₀) (p : Profile ε ν)
    (hδ : δ ∈ Ioc (0:ℝ) 1) (ht : 2*C*δ^q ≤ 1/3) :
    δ < kc ν q 0 ∧ √(c/3) * δ ^ 2 * d q ≤ sigma ν q δ 0 := by
  have s := w.scales q hq ε hε
  have hd := d_pos s.exponent
  have hp := hδ.1
  have hm := (m_frequency s p ⟨le_rfl,by positivity⟩ le_rfl hp.le
    (hδ.2.trans s.large.le)).2
  rw [zero_rpow s.exponent.1.ne',sub_zero] at hm
  have h₁ : d q / 3 ≤ -m ν q δ 0 := by
    linarith only [m_origin s p,hm,mul_le_mul_of_nonneg_right (w.even_upper q hq)
      (rpow_nonneg hp.le q),mul_le_mul_of_nonneg_right ht hd.le]
  have hc : δ < kc ν q 0 := by
    rcases lt_trichotomy δ (kc ν q 0) with h|h|h
    · exact h
    · rw [h,kc_root s p ⟨le_rfl,(Bstar_pos s p).le⟩] at h₁
      linarith
    linarith only [m_above s p le_rfl h,h₁,hd]
  have h₂ : c * d q * δ ^ 2 ≤ Klo q R δ 0 := by
    rw [Klo,mul_zero,zero_add]
    exact mul_le_mul_of_nonneg_right (w.odd_lower q hq) (sq_nonneg _)
  have h₃ := (mul_le_mul h₁ h₂
    (mul_nonneg (mul_pos w.low hd).le (sq_nonneg _))
    ((by positivity : 0 ≤ d q / 3).trans h₁)).trans (tauSq_band s p hp le_rfl hc).2.1
  refine ⟨hc,le_of_sq_le_sq ?_ (sigma_nonneg _ _ _ hp.le)⟩
  have := w.low
  rw [sigma_sq s p hp le_rfl,mul_pow,mul_pow,sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h₃ (sq_nonneg δ)]

theorem CommonScales.sigma_upper (w : CommonScales q₀ R ε₀ c C)
    (hq : q ∈ Ico q₀ 1) (hε : ε ∈ Ioc 0 ε₀) (p : Profile ε ν)
    (hk : 0 < k) (hc : k < kc ν q 0) :
    sigma ν q k 0 ≤ 2 * √C * R ^ 2 * d q := by
  have s := w.scales q hq ε hε
  have hd := d_pos s.exponent
  have hC := w.high
  have hr := hc.trans (kc_lt s p le_rfl)
  have ht := tauSq_upper s p hk le_rfl hc.le
  rw [Khi,mul_zero,zero_add] at ht
  have h₁ := ht.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (w.odd_upper q hq) (sq_nonneg k)) (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  rw [sigma_sq s p hk le_rfl,mul_pow,mul_pow,mul_pow,sq_sqrt hC.le]
  have h₂ := pow_le_pow_left₀ hk.le hr.le 4
  linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg k),
    mul_le_mul_of_nonneg_right h₂ (mul_nonneg hC.le (sq_nonneg (d q)))]

/-- The maximizing frequency may depend on the profile and the exponent.
The lower test frequency and the rate constants do not. -/
theorem sigma_uniform_maximum (hq₀ : q₀ ∈ Ioo (0:ℝ) 1) :
    ∃ R ε₀ δ a A : ℝ, 0 < ε₀ ∧ 0 < δ ∧ 0 < a ∧ 0 < A ∧
      ∀ q ∈ Ico q₀ 1, ∀ ε ∈ Ioc 0 ε₀, Scales q R ε ∧
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], Profile ε ν →
        δ < kc ν q 0 ∧ a * (1-q) ≤ sigma ν q δ 0 ∧
        ∃ k ∈ Ioo 0 (kc ν q 0), sigma ν q k 0 ≤ A * (1-q) ∧
          ∀ h : ℝ, 0 ≤ h → sigma ν q h 0 ≤ sigma ν q k 0 := by
  obtain ⟨R,ε₀,c,C,w⟩ := common_scales_exist hq₀
  obtain ⟨δ,hδ,ht⟩ := common_test_frequency hq₀ w.high
  obtain ⟨a,A,ha,hA,h⟩ := d_uniform hq₀
  have := w.low
  have := w.high
  have := hδ.1
  have := zero_lt_one.trans w.large
  refine ⟨R,ε₀,δ,√(c/3)*δ^2*a,2*√C*R^2*A,w.width,hδ.1,by positivity,by positivity,?_⟩
  intro q hq ε hε
  have s := w.scales q hq ε hε
  refine ⟨s,?_⟩
  intro μ _ p
  obtain ⟨hk,hl⟩ := w.test_lower hq hε p hδ (ht _ hq)
  obtain ⟨k,hk',hm⟩ := sigma_maximum_exists s p ⟨le_rfl,Bstar_pos s p⟩
  refine ⟨hk,?_,k,hk',?_,hm⟩
  · rw [mul_assoc _ a]
    exact (mul_le_mul_of_nonneg_left (h _ hq).1 (by positivity)).trans hl
  rw [mul_assoc _ A]
  exact (w.sigma_upper hq hε p hk'.1 hk'.2).trans
    (mul_le_mul_of_nonneg_left (h _ hq).2 (by positivity))

end GsqgSingular.Band
