/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.MonotoneBandBounds
public import GsqgSingular.BandWave

@[expose] public section

/-!
# Two uniform derivative windows

The long-wave shear derivative stays positive at small shear. Near
the other endpoint both derivatives are bounded away from zero with
negative sign. The statements include the right derivative at zero
shear and the limiting Hellmann values on the positive cutoff.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace Topology
namespace GsqgSingular.Band

variable {q R ε k B η : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] {z : ℝ × ℝ}

theorem formOp_deriv_continuousOn (s : Scales q R ε) (p : Profile ε ν)
    (hη : η ∈ Icc (0:ℝ) 2) :
    ContinuousOn (fun z : ℝ × ℝ => deriv (fun k => formOp s p k z.2 η) z.1)
      (activeBand ν q) := by
  let A (w : ℝ × ℝ) := formOp s p w.1 w.2 η
  have h (w) (hw : w ∈ activeBand ν q) : AnalyticAt ℝ A w :=
    formOp_joint_analyticAt s p hη hw.1
  have hc : ContinuousOn (fun w => fderiv ℝ A w (1,0)) (activeBand ν q) := by
    intro w hw
    have hd : ContDiffAt ℝ 1 A w := (h w hw).contDiffAt
    exact ((hd.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).continuousWithinAt
  refine hc.congr ?_
  intro w hw
  exact ((h w hw).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq w.1
    ((hasDerivAt_id' w.1).prodMk (hasDerivAt_const w.1 w.2)) rfl).deriv

theorem phaseFrequency_continuousOn (s : Scales q R ε) (p : Profile ε ν) :
    ContinuousOn (fun z : ℝ × ℝ => phaseFrequency s p z.1 z.2) (activeBand ν q) := by
  intro w hw
  have hK := formOp_deriv_continuousOn s p ⟨le_rfl,by norm_num⟩ w hw
  have hD := formOp_deriv_continuousOn s p ⟨by norm_num,le_rfl⟩ w hw
  have hx := (phaseXi_analyticOn s p w hw).continuousWithinAt
  have hy := (phaseEta_analyticOn s p w hw).continuousWithinAt
  exact ((tauSq_joint_continuousOn s p w hw).mul (hy.inner (hK.clm_apply hy))).sub
    (hx.inner (hD.clm_apply hx))

theorem phaseShear_continuousOn (s : Scales q R ε) (p : Profile ε ν) :
    ContinuousOn (fun z : ℝ × ℝ => phaseShear s p z.1 z.2) (activeBand ν q) := by
  intro w hw
  have hY : ContinuousWithinAt (fun _ => shearOp s p) (activeBand ν q) w :=
    continuousWithinAt_const
  have hx := (phaseXi_analyticOn s p w hw).continuousWithinAt
  have hy := (phaseEta_analyticOn s p w hw).continuousWithinAt
  unfold phaseShear
  simp only [← shearOp_self s p]
  exact ((tauSq_joint_continuousOn s p w hw).mul (hy.inner (hY.clm_apply hy))).sub
    (hx.inner (hY.clm_apply hx))

theorem phase_endpoint_negative (s : Scales q R ε) (p : Profile ε ν)
    (hB : B ∈ Ico 0 (Bstar ν q)) :
    phaseFrequency s p (kc ν q B) B < 0 ∧ phaseShear s p (kc ν q B) B < 0 := by
  have hk := kc_pos s p hB.1 hB.2
  have hz : (kc ν q B,B) ∈ activeBand ν q := ⟨hk,hB.1,le_rfl⟩
  have hx : phaseXi s p (kc ν q B,B) ≠ 0 := by
    intro h
    have he := (phase_normalized s p hz).pair
    rw [h,inner_zero_left] at he
    exact zero_ne_one he
  have hy := (mul_pos (by norm_num : (0:ℝ) < 3/4)
    (sq_pos_of_pos (norm_pos_iff.mpr hx))).trans_le ((shearOp_bounds s p).2 _)
  rw [shearOp_self] at hy
  have hd := formOp_deriv_pos s p ⟨by norm_num,le_rfl⟩ hk B hx
  simp only [phaseFrequency,phaseDerivative,phaseShear,(tauSq_edge s p hB.1 hB.2).1,
    zero_mul,zero_sub]
  exact ⟨neg_neg_of_pos hd,neg_neg_of_pos hy⟩

theorem phase_upper_near (s : Scales q R ε) (p : Profile ε ν) (hB : B ∈ Ico 0 (Bstar ν q)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ w in 𝓝[activeBand ν q] (kc ν q B,B),
      -phaseFrequency s p w.1 w.2 ∈ Icc c C ∧ -phaseShear s p w.1 w.2 ∈ Icc c C := by
  let u := -phaseFrequency s p (kc ν q B) B
  let v := -phaseShear s p (kc ν q B) B
  obtain ⟨ha,hb⟩ := phase_endpoint_negative s p hB
  have hu : 0 < u := neg_pos.mpr ha
  have hv : 0 < v := neg_pos.mpr hb
  have hz : (kc ν q B,B) ∈ activeBand ν q := ⟨kc_pos s p hB.1 hB.2,hB.1,le_rfl⟩
  have hc := lt_min hu hv
  have hC := hu.trans_le (le_max_left u v)
  refine ⟨min u v / 2,max u v + 1,half_pos hc,add_pos hC zero_lt_one,?_⟩
  exact ((phaseFrequency_continuousOn s p _ hz).neg.tendsto.eventually
    (Icc_mem_nhds ((half_lt_self hc).trans_le (min_le_left u v))
      ((le_max_left u v).trans_lt (lt_add_one _)))).and
    ((phaseShear_continuousOn s p _ hz).neg.tendsto.eventually
      (Icc_mem_nhds ((half_lt_self hc).trans_le (min_le_right u v))
        ((le_max_right u v).trans_lt (lt_add_one _))))

theorem phase_lower_near (s : Scales q R ε) (p : Profile ε ν) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ w in 𝓝[activeBand ν q] (0,0), c ≤ phaseShear s p w.1 w.2 := by
  let f (w : ℝ × ℝ) := 3/4*((-m ν q w.1 w.2)/(2*ratioK q R)) -
    5/2*(omegaHigh q R * omegaBand q w.1 w.2)
  have hd := d_pos s.exponent
  have h₀ : ((0:ℝ),0) ∈ rectangle q R := ⟨⟨le_rfl,s.Rpos.le⟩,le_rfl,by positivity⟩
  have hs : activeBand ν q ⊆ rectangle q R := by
    intro w hw
    have h : w.2 < Bstar ν q := lt_of_not_ge fun h => (hw.1.trans_le hw.2.2).ne'
      (kc_zero s p h)
    exact ⟨⟨hw.1.le,(activeBand_lt s p hw).le⟩,shear_range s p ⟨hw.2.1,h.le⟩⟩
  have hm := (m_joint_continuousOn s p _ h₀).mono hs
  have hw : Continuous (fun w : ℝ × ℝ => omegaBand q w.1 w.2) := by
    unfold omegaBand
    fun_prop
  have hf : ContinuousWithinAt f (activeBand ν q) (0,0) :=
    (continuousWithinAt_const.mul (hm.neg.div_const _)).sub
      (continuousWithinAt_const.mul (continuousWithinAt_const.mul hw.continuousWithinAt))
  have hp : 0 < f (0,0) := by
    have hn : 0 < -m ν q 0 0 := by linarith only [m_origin s p,hd]
    have hr := ratioK_pos s
    change 0 < 3/4*((-m ν q 0 0)/(2*ratioK q R)) - 5/2*(omegaHigh q R * omegaBand q 0 0)
    rw [show omegaBand q 0 0 = 0 by simp [omegaBand],mul_zero,mul_zero,sub_zero]
    positivity
  refine ⟨_,half_pos hp,?_⟩
  filter_upwards [self_mem_nhdsWithin,hf.tendsto.eventually (Ici_mem_nhds (half_lt_self hp))]
    with w h h'
  exact (mem_Ici.mp h').trans (phaseShear_bounds s p h.1 h.2.1 h.2.2).1

/-- The two windows and comparison constants can be fixed before
choosing any shear between zero and B₁. -/
theorem phase_derivative_windows (s : Scales q R ε) (p : Profile ε ν) :
    ∃ k₁ k₂ B₁ c C : ℝ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ ∈ Ico (3 * kc ν q 0 / 4) (kc ν q 0) ∧
      0 < B₁ ∧ k₂ < kc ν q B₁ ∧ 0 < c ∧ 0 < C ∧
      ∀ B ∈ Icc 0 B₁,
        (∀ k ∈ Ioc 0 k₁, c ≤ derivWithin (fun b => tauSq ν q k b) (Ici 0) B) ∧
        ∀ k ∈ Ico k₂ (kc ν q B),
          -derivWithin (fun b => tauSq ν q k b) (Ici 0) B ∈ Icc c C ∧
          -deriv (fun h => tauSq ν q h B) k ∈ Icc c C ∧
          tauSq ν q k B ∈ Icc (c * (kc ν q B-k)) (C * (kc ν q B-k)) := by
  let K := kc ν q 0
  have hK : 0 < K := kc_pos s p le_rfl (Bstar_pos s p)
  obtain ⟨a,ha,h₁⟩ := phase_lower_near s p
  obtain ⟨b,A,hb,hA,h₂⟩ := phase_upper_near s p ⟨le_rfl,Bstar_pos s p⟩
  obtain ⟨r,hr,hL⟩ := Metric.mem_nhdsWithin_iff.mp h₁
  obtain ⟨u,hu,hH⟩ := Metric.mem_nhdsWithin_iff.mp h₂
  obtain ⟨k₂,hk₂,hk₂'⟩ := exists_between (max_lt (by linarith : 3*K/4 < K) (sub_lt_self K hu))
  have hk₂p : 0 < k₂ := (by positivity : 0 < 3*K/4).trans (max_lt_iff.mp hk₂).1
  obtain ⟨k₁,hk₁,hk₁'⟩ := exists_between (lt_min hk₂p hr)
  have hc : Tendsto (kc ν q) (𝓝[>] 0) (𝓝 K) :=
    ((kc_contDiffOn s p).continuousOn 0 le_rfl).tendsto.mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)
  obtain ⟨B₁,hB₁,hkB⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (lt_min hr hu))).and
    (hc.eventually (Ioi_mem_nhds hk₂'))).exists
  have hB₁p := hB₁.1
  have hB₁' := lt_min_iff.mp hB₁.2
  let c := min a (min b (edgeLower q R k₂))
  let C := max A (edgeUpper q R k₂ B₁)
  have hc' : 0 < c := lt_min ha (lt_min hb (edgeLower_pos s hk₂p))
  have hC : 0 < C := hA.trans_le (le_max_left _ _)
  have hcb : c ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have hcL : c ≤ edgeLower q R k₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hAC : A ≤ C := le_max_left _ _
  refine ⟨k₁,k₂,B₁,c,C,hk₁,(lt_min_iff.mp hk₁').1,
    ⟨(max_lt_iff.mp hk₂).1.le,hk₂'⟩,hB₁p,hkB,hc',hC,?_⟩
  intro B hB
  have hrB : k₂ < kc ν q B := (mem_Ioi.mp hkB).trans_le (kc_anti s p hB.1 hB.2)
  constructor
  · intro k hk
    have ht := hk.2.trans_lt hk₁'
    have hact := (lt_min_iff.mp ht).1.trans hrB
    have hm : (k,B) ∈ Metric.ball ((0:ℝ),0) r := by
      rw [Metric.mem_ball,Prod.dist_eq]
      change max (dist k 0) (dist B 0) < r
      rw [Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,abs_of_nonneg hk.1.le,
        abs_of_nonneg hB.1]
      exact max_lt (lt_min_iff.mp ht).2 (hB.2.trans_lt hB₁'.1)
    rw [(tauSq_shear_hasDerivWithinAt_nonneg s p hk.1 hB.1 hact).derivWithin
      (uniqueDiffOn_Ici 0 B hB.1)]
    exact (min_le_left _ _).trans (hL ⟨hm,hk.1,hB.1,hact.le⟩)
  intro k hk
  have hp := hk₂p.trans_le hk.1
  have ht := hk.2.trans_le (kc_anti s p le_rfl hB.1)
  have hm : (k,B) ∈ Metric.ball (K,0) u := by
    rw [Metric.mem_ball,Prod.dist_eq]
    change max (dist k K) (dist B 0) < u
    rw [Real.dist_eq,Real.dist_eq,sub_zero,abs_of_nonpos (sub_nonpos.mpr ht.le),
      abs_of_nonneg hB.1]
    exact max_lt (by linarith [(max_lt_iff.mp hk₂).2,hk.1]) (hB.2.trans_lt hB₁'.2)
  obtain ⟨hf,hs⟩ := hH ⟨hm,hp,hB.1,hk.2.le⟩
  rw [(tauSq_shear_hasDerivWithinAt_nonneg s p hp hB.1 hk.2).derivWithin
    (uniqueDiffOn_Ici 0 B hB.1),(tauSq_frequency_hasDerivAt s p hp hB.1 hk.2).deriv]
  have he : edgeUpper q R k₂ B ≤ C := by
    refine le_trans ?_ (le_max_right A _)
    unfold edgeUpper Khi
    have := s.exponent.1
    have := L_pos s.exponent zero_lt_one 0
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hB.2 (by norm_num)) le_rfl) (by positivity)
  have hd := tauSq_distance s p hk₂p hk.1 hB.1 hk.2.le
  have hn := sub_nonneg.mpr hk.2.le
  exact ⟨⟨hcb.trans hs.1,hs.2.trans hAC⟩,⟨hcb.trans hf.1,hf.2.trans hAC⟩,
    (mul_le_mul_of_nonneg_right hcL hn).trans hd.1,
    hd.2.trans (mul_le_mul_of_nonneg_right he hn)⟩

end GsqgSingular.Band
