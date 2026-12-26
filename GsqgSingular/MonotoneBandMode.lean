/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.MonotoneBandRate
public import GsqgSingular.MonotoneBandGround
public import GsqgSingular.MonotoneBandPencil

@[expose] public section

/-!
# Analyticity of the squared phase rate and the mean-normalized mode

The first equation determines the second vector by the inverse odd
block. The remaining equation is a simple pencil with parameter τ².
At a positive cutoff its rank-one gap is still valid, so the same
analyticity holds relative to the closed active parameter set.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace Topology
namespace GsqgSingular.Band

variable {q R ε : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] {z : ℝ × ℝ}

def levelVector (s : Scales q R ε) (p : Profile ε ν) (z : ℝ × ℝ) : Space ν := by
  classical
  exact if hz : z ∈ activeBand ν q then
    (tauSq_closed s p hz.1 hz.2.1 hz.2.2).2.2.2.choose else 0

def responseVector (s : Scales q R ε) (p : Profile ε ν) (z : ℝ × ℝ) :=
  oddInverse s p z (levelVector s p z)

theorem levelVector_spec (s : Scales q R ε) (p : Profile ε ν) (hz : z ∈ activeBand ν q) :
    Level ν q z.1 z.2 (tauSq ν q z.1 z.2) (levelVector s p z) (responseVector s p z) := by
  classical
  rw [responseVector,levelVector,dite_eq_left hz]
  obtain ⟨y,hy⟩ := (tauSq_closed s p hz.1 hz.2.1 hz.2.2).2.2.2.choose_spec
  rw [← hy.response.eq_inverse s p hz]
  exact hy

def levelOp (s : Scales q R ε) (p : Profile ε ν) (z : ℝ × ℝ) :=
  formOp s p z.1 z.2 2 + tauSq ν q z.1 z.2 • oddInverse s p z

theorem levelOp_spec (s : Scales q R ε) (p : Profile ε ν) (hz : z ∈ activeBand ν q) :
    ⟪e ν,levelVector s p z⟫_ℝ = 1 ∧ levelOp s p z (levelVector s p z) = 0 := by
  have hl := levelVector_spec s p hz
  refine ⟨hl.mean_one,ext_inner_right ℝ fun y => ?_⟩
  change ⟪formOp s p z.1 z.2 2 (levelVector s p z) +
    tauSq ν q z.1 z.2 • responseVector s p z,y⟫_ℝ = _
  rw [inner_add_left,formOp_inner,hl.eqn y,real_inner_smul_left,inner_zero_left]
  ring

theorem levelOp_gap (s : Scales q R ε) (p : Profile ε ν) (hz : z ∈ activeBand ν q)
    (x : Space ν) :
    gap q R / 2 * ‖x‖ ^ 2 ≤ ⟪x,levelOp s p z x⟫_ℝ + gap q R * ⟪e ν,x⟫_ℝ ^ 2 := by
  have hl := levelVector_spec s p hz
  have hd := D_gap s p (Lp.memLp x) ⟨hz.1.le,(activeBand_lt s p hz).le⟩ hz.2.1
  rw [variance,mean_space,mass_space,D] at hd
  have hc : gap q R / 2 ≤ gap q R + (3/4 * z.2 - 2 * d q) := by
    linarith only [s.tall,L_nonneg s.exponent R 0,d_pos s.exponent,hz.2.1]
  change gap q R / 2 * ‖x‖ ^ 2 ≤
    ⟪x,formOp s p z.1 z.2 2 x + tauSq ν q z.1 z.2 • oddInverse s p z x⟫_ℝ + _
  rw [inner_add_right,real_inner_smul_right,formOp_self]
  linarith only [hd,mul_le_mul_of_nonneg_right hc (sq_nonneg ‖x‖),
    mul_nonneg hl.nonneg (oddInverse_nonneg s p hz x)]

theorem levelOp_orthogonal (s : Scales q R ε) (p : Profile ε ν)
    (hz : z ∈ activeBand ν q) (x : Space ν) :
    ⟪levelVector s p z,levelOp s p z x⟫_ℝ = 0 := by
  have hs (v : Space ν) : ⟪levelOp s p z v,x⟫_ℝ = ⟪v,levelOp s p z x⟫_ℝ := by
    have hD : ⟪formOp s p z.1 z.2 2 v,x⟫_ℝ =
        ⟪v,formOp s p z.1 z.2 2 x⟫_ℝ := formOp_symmetric s p _ _ _ _ _
    simp only [levelOp,add_apply,smul_apply,inner_add_left,inner_add_right,hD,
      real_inner_smul_left,real_inner_smul_right,oddInverse_symm s p hz]
  rw [← hs,(levelOp_spec s p hz).2,inner_zero_left]

theorem levelOp_continuousOn (s : Scales q R ε) (p : Profile ε ν) :
    ContinuousOn (levelOp s p) (activeBand ν q) := by
  have hD := (formOp_continuousOn s p (show (2:ℝ) ∈ Icc 0 2 by norm_num)).mono
    (show activeBand ν q ⊆ {z : ℝ × ℝ | 0 ≤ z.1} from fun _ hw => hw.1.le)
  have hK : ContinuousOn (oddInverse s p) (activeBand ν q) :=
    fun _ hz => (oddInverse_analyticAt s p hz).continuousAt.continuousWithinAt
  exact hD.add ((tauSq_joint_continuousOn s p).smul hK)

theorem levelVector_continuousOn (s : Scales q R ε) (p : Profile ε ν) :
    ContinuousOn (levelVector s p) (activeBand ν q) := by
  intro z hz
  have hd := tendsto_iff_norm_sub_tendsto_zero.mp (levelOp_continuousOn s p z hz)
  have ht : Tendsto (fun w => 4 / gap q R * ‖levelOp s p w - levelOp s p z‖)
      (𝓝[activeBand ν q] z) (𝓝 0) := by
    simpa only [mul_zero] using hd.const_mul (4 / gap q R)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht)
  filter_upwards [self_mem_nhdsWithin] with w hw
  refine normalized_kernel_change s.gap_pos (levelOp_gap s p hz) (levelOp_spec s p hz)
    (levelOp_spec s p hw) ?_
  have hh := ((levelVector_spec s p hw).variance s p hw.1 (activeBand_lt s p hw).le hw.2.1).2.1
  nlinarith

theorem levelVector_pairing_pos (s : Scales q R ε) (p : Profile ε ν)
    (hz : z ∈ activeBand ν q) :
    0 < ⟪levelVector s p z,responseVector s p z⟫_ℝ :=
  (levelVector_spec s p hz).response.positive s p hz.1 hz.2.1
    (levelVector_spec s p hz).nonzero

theorem level_analyticWithinAt (s : Scales q R ε) (p : Profile ε ν)
    (hz : z ∈ activeBand ν q) :
    AnalyticWithinAt ℝ (fun w : ℝ × ℝ => tauSq ν q w.1 w.2) (activeBand ν q) z ∧
    AnalyticWithinAt ℝ (levelVector s p) (activeBand ν q) z :=
  analytic_simple_pencil hz (tauSq_joint_continuousOn s p z hz)
    (levelVector_continuousOn s p z hz)
    (formOp_joint_analyticAt s p ⟨by norm_num,le_rfl⟩ hz.1) (oddInverse_analyticAt s p hz)
    (fun _ hw => levelOp_spec s p hw) (levelOp_orthogonal s p hz)
    (levelVector_pairing_pos s p hz).ne' s.gap_pos (half_pos s.gap_pos) (levelOp_gap s p hz)

theorem tauSq_analyticOn (s : Scales q R ε) (p : Profile ε ν) :
    AnalyticOn ℝ (fun w : ℝ × ℝ => tauSq ν q w.1 w.2) (activeBand ν q) :=
  fun _ hz => (level_analyticWithinAt s p hz).1

theorem levelVector_analyticOn (s : Scales q R ε) (p : Profile ε ν) :
    AnalyticOn ℝ (levelVector s p) (activeBand ν q) :=
  fun _ hz => (level_analyticWithinAt s p hz).2

theorem responseVector_analyticOn (s : Scales q R ε) (p : Profile ε ν) :
    AnalyticOn ℝ (responseVector s p) (activeBand ν q) := by
  intro z hz
  have hu := ((ContinuousLinearMap.id ℝ (Space ν →L[ℝ] Space ν)).analyticAt_bilinear
    (oddInverse s p z,levelVector s p z)).comp₂_analyticWithinAt
      (oddInverse_analyticAt s p hz).analyticWithinAt (levelVector_analyticOn s p z hz)
  exact hu

end GsqgSingular.Band
