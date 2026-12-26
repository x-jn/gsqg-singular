/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.MonotoneBandCritical

@[expose] public section

/-!
# Derivative of the critical frequency

Pair the nullspace equation at each shear with the normalized null
vector at the other. This gives an exact secant identity. Continuity
of the normalized vectors and norm differentiability of the first
block give the derivative, including the right derivative at zero.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace Topology
namespace GsqgSingular.Band

variable {q R ε B b : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

private def criticalSec (s : Scales q R ε) (p : Profile ε ν) (B b : ℝ) : ℝ :=
  ⟪criticalVector s p B, _root_.slope (fun k => formOp s p k 0 2)
    (kc ν q B) (kc ν q b) (criticalVector s p b)⟫_ℝ

private def criticalShear (s : Scales q R ε) (p : Profile ε ν) (B b : ℝ) : ℝ :=
  ⟪criticalVector s p B, shearOp s p (criticalVector s p b)⟫_ℝ

private theorem critical_secant_identity (s : Scales q R ε) (p : Profile ε ν)
    (hb : b ∈ Icc 0 (Bstar ν q)) (hB : B ∈ Icc 0 (Bstar ν q)) :
    (kc ν q b - kc ν q B) * criticalSec s p B b +
      (b - B) * criticalShear s p B b = 0 := by
  let v := criticalVector s p
  let A (k : ℝ) := formOp s p k 0 2
  let K := kc ν q
  have hb₀ : ⟪v B,formOp s p (K b) b 2 (v b)⟫_ℝ = 0 := by
    change ⟪v B,formOp s p (kc ν q b) b 2 (criticalVector s p b)⟫_ℝ = 0
    rw [(criticalVector_spec s p hb).2,inner_zero_right]
  have hB₀ : ⟪v B,formOp s p (K B) B 2 (v b)⟫_ℝ = 0 := by
    have hs : ⟪formOp s p (K B) B 2 (v B),v b⟫_ℝ =
        ⟪v B,formOp s p (K B) B 2 (v b)⟫_ℝ := formOp_symmetric s p (K B) B 2 _ _
    rw [← hs]
    change ⟪formOp s p (kc ν q B) B 2 (criticalVector s p B),v b⟫_ℝ = 0
    rw [(criticalVector_spec s p hB).2,inner_zero_left]
  rw [formOp_shear] at hb₀ hB₀
  change ⟪v B,A (K b) (v b) + b • shearOp s p (v b)⟫_ℝ = 0 at hb₀
  change ⟪v B,A (K B) (v b) + B • shearOp s p (v b)⟫_ℝ = 0 at hB₀
  rw [inner_add_right,real_inner_smul_right] at hb₀ hB₀
  have hS : (K b - K B) • (_root_.slope A (K B) (K b) (v b)) =
      A (K b) (v b) - A (K B) (v b) := by
    have h := sub_smul_slope A (K B) (K b)
    rw [vsub_eq_sub] at h
    exact congrArg (fun T : Space ν →L[ℝ] Space ν => T (v b)) h
  change (K b - K B) * ⟪v B,_root_.slope A (K B) (K b) (v b)⟫_ℝ +
    (b - B) * ⟪v B,shearOp s p (v b)⟫_ℝ = 0
  rw [← real_inner_smul_right,hS,inner_sub_right]
  linarith only [hb₀,hB₀]

/-- The frequency derivative of the first block on its mean-normalized null vector. -/
def criticalSpeed (s : Scales q R ε) (p : Profile ε ν) (B : ℝ) : ℝ :=
  ⟪criticalVector s p B,deriv (fun k => formOp s p k 0 2) (kc ν q B)
    (criticalVector s p B)⟫_ℝ

theorem criticalSpeed_pos (s : Scales q R ε) (p : Profile ε ν)
    (hB : B ∈ Ico 0 (Bstar ν q)) : 0 < criticalSpeed s p B :=
  formOp_deriv_pos s p ⟨by norm_num,le_rfl⟩ (kc_pos s p hB.1 hB.2) 0
    (criticalVector_ne s p ⟨hB.1,hB.2.le⟩)

/-- Shear derivative of the cutoff expressed in the null direction. -/
def criticalSlope (s : Scales q R ε) (p : Profile ε ν) (B : ℝ) : ℝ :=
  -⟪criticalVector s p B,shearOp s p (criticalVector s p B)⟫_ℝ / criticalSpeed s p B

theorem criticalSlope_neg (s : Scales q R ε) (p : Profile ε ν)
    (hB : B ∈ Ico 0 (Bstar ν q)) : criticalSlope s p B < 0 := by
  have hv := norm_pos_iff.mpr (criticalVector_ne s p ⟨hB.1,hB.2.le⟩)
  have hn := lt_of_lt_of_le (by positivity : 0 < 3/4 * ‖criticalVector s p B‖ ^ 2)
    ((shearOp_bounds s p).2 (criticalVector s p B))
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hn) (criticalSpeed_pos s p hB)

private theorem criticalSec_tendsto (s : Scales q R ε) (p : Profile ε ν)
    (hB : B ∈ Ico 0 (Bstar ν q)) :
    Tendsto (criticalSec s p B) (𝓝[Ico 0 (Bstar ν q) \ {B}] B) (𝓝 (criticalSpeed s p B)) := by
  let S := Ico 0 (Bstar ν q) \ {B}
  have hB' : B ∈ Icc 0 (Bstar ν q) := ⟨hB.1,hB.2.le⟩
  have hm : S ⊆ Icc 0 (Bstar ν q) := fun _ hb => ⟨hb.1.1,hb.1.2.le⟩
  have hK : Tendsto (kc ν q) (𝓝[S] B) (𝓝[≠] (kc ν q B)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨((kc_continuous s p) B hB').mono hm,?_⟩
    filter_upwards [self_mem_nhdsWithin] with b hb
    change kc ν q b ≠ kc ν q B
    have hn : b ≠ B := hb.2
    rcases lt_or_gt_of_ne hn with hl|hg
    · exact (kc_strict s p hb.1.1 hl hB.2.le).ne'
    · exact (kc_strict s p hB.1 hg hb.1.2.le).ne
  have hv : Tendsto (criticalVector s p) (𝓝[S] B) (𝓝 (criticalVector s p B)) :=
    ((criticalVector_continuous s p) B hB').mono hm
  have hd := (formOp_differentiableAt s p (show (2:ℝ) ∈ Icc 0 2 by norm_num)
    (kc_pos s p hB.1 hB.2) 0).hasDerivAt.tendsto_slope.comp hK
  have hc : Continuous (fun z : (Space ν →L[ℝ] Space ν) × Space ν =>
      ⟪criticalVector s p B,z.1 z.2⟫_ℝ) :=
    continuous_const.inner (continuous_fst.clm_apply continuous_snd)
  have hh := (hc.tendsto (deriv (fun k => formOp s p k 0 2) (kc ν q B),
    criticalVector s p B)).comp (hd.prodMk_nhds hv)
  exact hh

theorem kc_hasDerivWithinAt (s : Scales q R ε) (p : Profile ε ν)
    (hB : B ∈ Ico 0 (Bstar ν q)) :
    HasDerivWithinAt (kc ν q) (criticalSlope s p B) (Ici 0) B := by
  have hB' : B ∈ Icc 0 (Bstar ν q) := ⟨hB.1,hB.2.le⟩
  refine HasDerivWithinAt.mono_of_mem_nhdsWithin (t := Ico 0 (Bstar ν q)) ?_ ?_
  · rw [hasDerivWithinAt_iff_tendsto_slope]
    have hm : Ico 0 (Bstar ν q) \ {B} ⊆ Icc 0 (Bstar ν q) := fun _ hb =>
      ⟨hb.1.1,hb.1.2.le⟩
    have hv := ((criticalVector_continuous s p) B hB').mono hm
    have hc : Continuous (fun x : Space ν => ⟪criticalVector s p B,shearOp s p x⟫_ℝ) :=
      continuous_const.inner (shearOp s p).continuous
    have hn : Tendsto (criticalShear s p B) (𝓝[Ico 0 (Bstar ν q) \ {B}] B)
        (𝓝 (criticalShear s p B B)) := (hc.tendsto _).comp hv
    have hd := criticalSec_tendsto s p hB
    have hp := criticalSpeed_pos s p hB
    refine (hn.neg.div hd hp.ne').congr' ?_
    filter_upwards [self_mem_nhdsWithin,hd.eventually (Ioi_mem_nhds hp)] with b hb hpos
    have hne : b ≠ B := hb.2
    rw [slope_def_field]
    apply (div_eq_div_iff (mem_Ioi.mp hpos).ne' (sub_ne_zero.mpr hne)).mpr
    linarith only [critical_secant_identity s p (hm hb) hB']
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hB.2)]
      with b hb hb'
    exact ⟨hb,hb'⟩

theorem kc_differentiableOn (s : Scales q R ε) (p : Profile ε ν) :
    DifferentiableOn ℝ (kc ν q) (Ico 0 (Bstar ν q)) :=
  fun _ hB => ((kc_hasDerivWithinAt s p hB).mono Ico_subset_Ici_self).differentiableWithinAt

theorem kc_hasDerivAt (s : Scales q R ε) (p : Profile ε ν)
    (hB : B ∈ Ioo 0 (Bstar ν q)) : HasDerivAt (kc ν q) (criticalSlope s p B) B :=
  (kc_hasDerivWithinAt s p ⟨hB.1.le,hB.2⟩).hasDerivAt (Ici_mem_nhds hB.1)

theorem kc_deriv_neg (s : Scales q R ε) (p : Profile ε ν)
    (hB : B ∈ Ioo 0 (Bstar ν q)) : deriv (kc ν q) B < 0 := by
  rw [(kc_hasDerivAt s p hB).deriv]
  exact criticalSlope_neg s p ⟨hB.1.le,hB.2⟩

end GsqgSingular.Band
