/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.MonotoneBandNormalization
public import GsqgSingular.MonotoneBandRayleigh

@[expose] public section

/-!
# Hellmann identity in the active band

Use the exact two-parameter identity on normalized pairs before taking
a limit. This proof also covers one-sided derivatives at zero shear and
at a positive cutoff.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace Topology
namespace GsqgSingular.Band

variable {q R ε k B : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

def phaseDerivative (s : Scales q R ε) (p : Profile ε ν) (z : ℝ × ℝ)
    (K D : Space ν →L[ℝ] Space ν) :=
  tauSq ν q z.1 z.2 * ⟪phaseEta s p z,K (phaseEta s p z)⟫_ℝ -
    ⟪phaseXi s p z,D (phaseXi s p z)⟫_ℝ

theorem tauSq_hasDerivWithinAt_path (s : Scales q R ε) (p : Profile ε ν)
    {z : ℝ → ℝ × ℝ} {U : Set ℝ} {t : ℝ} {K D : Space ν →L[ℝ] Space ν}
    (ht : t ∈ U) (hz : MapsTo z U (activeBand ν q)) (hc : ContinuousWithinAt z U t)
    (hK : HasDerivAt (fun b => formOp s p (z b).1 (z b).2 0) K t)
    (hD : HasDerivAt (fun b => formOp s p (z b).1 (z b).2 2) D t) :
    HasDerivWithinAt (fun b => tauSq ν q (z b).1 (z b).2)
      (phaseDerivative s p (z t) K D) U t := by
  let X b := phaseXi s p (z b)
  let Y b := phaseEta s p (z b)
  let M b := tauSq ν q (z b).1 (z b).2
  have hn (b : ℝ) (hb : b ∈ U) : Normalized ν q (z b).1 (z b).2 (M b) (X b) (Y b) :=
    phase_normalized s p (hz hb)
  have hX : ContinuousWithinAt X U t :=
    (phaseXi_analyticOn s p _ (hz ht)).continuousWithinAt.comp hc hz
  have hY : ContinuousWithinAt Y U t :=
    (phaseEta_analyticOn s p _ (hz ht)).continuousWithinAt.comp hc hz
  have hM : ContinuousWithinAt M U t := (tauSq_joint_continuousOn s p _ (hz ht)).comp hc hz
  have hv : Tendsto (fun b => ⟪X b,Y t⟫_ℝ) (𝓝[U \ {t}] t) (𝓝 1) := by
    have hi : Continuous (fun v => ⟪v,Y t⟫_ℝ) := continuous_id.inner continuous_const
    rw [← (hn t ht).pair]
    exact (hi.tendsto _).comp (hX.mono sdiff_subset).tendsto
  have hs := (((hM.mono sdiff_subset).tendsto.mul (inner_slope_tendsto hK hY (Y t))).sub
    (inner_slope_tendsto hD hX (X t))).div hv one_ne_zero
  rw [div_one,real_inner_comm (Y t) (K (Y t)),real_inner_comm (X t) (D (X t))] at hs
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine hs.congr' ?_
  filter_upwards [self_mem_nhdsWithin,hv.eventually (Ioi_mem_nhds zero_lt_one)] with b hb hp
  rw [Pi.div_apply,div_eq_iff (mem_Ioi.mp hp).ne',slope_def_module,slope_def_module,slope_def_field,
    smul_apply,smul_apply,sub_apply,sub_apply,real_inner_smul_left,real_inner_smul_left,
    inner_sub_left,inner_sub_left,formOp_inner,formOp_inner,formOp_inner,formOp_inner]
  change M b * ((b-t)⁻¹ * _) - (b-t)⁻¹ * _ = (M b - M t) / (b-t) * ⟪X b,Y t⟫_ℝ
  rw [div_eq_mul_inv]
  linarith only [congrArg ((b-t)⁻¹ * ·) ((hn t ht).secant (hn b hb.1))]

def phaseFrequency (s : Scales q R ε) (p : Profile ε ν) (k B : ℝ) :=
  phaseDerivative s p (k,B) (deriv (fun h => formOp s p h B 0) k)
    (deriv (fun h => formOp s p h B 2) k)

def phaseShear (s : Scales q R ε) (p : Profile ε ν) (k B : ℝ) :=
  tauSq ν q k B * Y ν (phaseEta s p (k,B)) - Y ν (phaseXi s p (k,B))

theorem tauSq_frequency_hasDerivWithinAt (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hB : 0 ≤ B) (hc : k ≤ kc ν q B) :
    HasDerivWithinAt (fun h => tauSq ν q h B) (phaseFrequency s p k B)
      (Ioc 0 (kc ν q B)) k :=
  tauSq_hasDerivWithinAt_path s p (z := fun h => (h,B)) ⟨hk,hc⟩
    (fun _ hh => ⟨hh.1,hB,hh.2⟩) (continuousWithinAt_id.prodMk continuousWithinAt_const)
    (formOp_differentiableAt s p ⟨le_rfl,by norm_num⟩ hk B).hasDerivAt
    (formOp_differentiableAt s p ⟨by norm_num,le_rfl⟩ hk B).hasDerivAt

theorem tauSq_frequency_hasDerivAt (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hB : 0 ≤ B) (hc : k < kc ν q B) :
    HasDerivAt (fun h => tauSq ν q h B) (phaseFrequency s p k B) k :=
  (tauSq_frequency_hasDerivWithinAt s p hk hB hc.le).hasDerivAt (Ioc_mem_nhds hk hc)

theorem tauSq_shear_hasDerivWithinAt (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hB : 0 ≤ B) (hc : k ≤ kc ν q B) :
    HasDerivWithinAt (fun b => tauSq ν q k b) (phaseShear s p k B)
      {b | 0 ≤ b ∧ k ≤ kc ν q b} B := by
  have h := tauSq_hasDerivWithinAt_path s p (z := fun b => (k,b))
    (U := {b | 0 ≤ b ∧ k ≤ kc ν q b}) (t := B) ⟨hB,hc⟩
    (fun _ hb => ⟨hk,hb⟩) (continuousWithinAt_const.prodMk continuousWithinAt_id)
    (formOp_hasDerivAt_shear s p k B 0) (formOp_hasDerivAt_shear s p k B 2)
  rwa [phaseDerivative,shearOp_self,shearOp_self] at h

theorem tauSq_shear_hasDerivWithinAt_nonneg (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hB : 0 ≤ B) (hc : k < kc ν q B) :
    HasDerivWithinAt (fun b => tauSq ν q k b) (phaseShear s p k B) (Ici 0) B := by
  apply (tauSq_shear_hasDerivWithinAt s p hk hB hc.le).mono_of_mem_nhdsWithin
  have hlt : B < Bstar ν q :=
    lt_of_not_ge fun h => (hk.trans hc).ne' (kc_zero s p h)
  have ht := (kc_hasDerivWithinAt s p ⟨hB,hlt⟩).continuousWithinAt.tendsto
  filter_upwards [self_mem_nhdsWithin,ht.eventually (Ioi_mem_nhds hc)] with b hb hb'
  exact ⟨hb,(mem_Ioi.mp hb').le⟩

theorem tauSq_shear_hasDerivAt (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hB : 0 < B) (hc : k < kc ν q B) :
    HasDerivAt (fun b => tauSq ν q k b) (phaseShear s p k B) B :=
  (tauSq_shear_hasDerivWithinAt_nonneg s p hk hB.le hc).hasDerivAt (Ici_mem_nhds hB)

end GsqgSingular.Band
