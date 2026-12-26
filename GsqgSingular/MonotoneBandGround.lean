/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.MonotoneBandCritical

@[expose] public section

/-!
# The normalized ground vector on the entire frequency-shear rectangle

The rank-one gap gives a continuous choice of the simple bottom
eigenvector. Its mean is one, so the normalization is compatible with
the null vector at the critical frequency.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace Topology
namespace GsqgSingular.Band

variable {q R ε k B : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
  {z w : ℝ × ℝ}

def rectangle (q R : ℝ) : Set (ℝ × ℝ) := (Icc 0 R) ×ˢ (Icc 0 (4 * d q))

/-- The first operator shifted by the infimum of its real Rayleigh quotients. -/
def groundOp (s : Scales q R ε) (p : Profile ε ν) (z : ℝ × ℝ) : Space ν →L[ℝ] Space ν :=
  formOp s p z.1 z.2 2 - m ν q z.1 z.2 • ContinuousLinearMap.id ℝ (Space ν)

def groundVector (s : Scales q R ε) (p : Profile ε ν) (z : ℝ × ℝ) : Space ν := by
  classical
  exact if hz : z ∈ rectangle q R then (minimum s p hz.1 hz.2).choose else 0

theorem groundVector_spec (s : Scales q R ε) (p : Profile ε ν) (hz : z ∈ rectangle q R) :
    ⟪e ν,groundVector s p z⟫_ℝ = 1 ∧ groundOp s p z (groundVector s p z) = 0 := by
  classical
  rw [groundVector,dite_eq_left hz]
  obtain ⟨h₁,h₂,_⟩ := (minimum s p hz.1 hz.2).choose_spec
  refine ⟨h₁,ext_inner_right ℝ fun x => ?_⟩
  rw [groundOp,sub_apply,smul_apply,
    ContinuousLinearMap.id_apply,inner_sub_left,real_inner_smul_left,formOp_inner,h₂,
    sub_self,inner_zero_left]

theorem groundVector_ne (s : Scales q R ε) (p : Profile ε ν) (hz : z ∈ rectangle q R) :
    groundVector s p z ≠ 0 := by
  intro h
  have he := (groundVector_spec s p hz).1
  rw [h,inner_zero_right] at he
  exact zero_ne_one he

theorem groundVector_eq_critical (s : Scales q R ε) (p : Profile ε ν)
    (hB : B ∈ Icc 0 (Bstar ν q)) :
    groundVector s p (kc ν q B,B) = criticalVector s p B := by
  have hz : (kc ν q B,B) ∈ rectangle q R :=
    ⟨⟨kc_nonneg ν q B,(kc_lt s p hB.1).le⟩,shear_range s p hB⟩
  have hu : D ν q (kc ν q B) B (criticalVector s p B) =
      m ν q (kc ν q B) B * ‖criticalVector s p B‖ ^ 2 := by
    rw [D,← formOp_self s p,(criticalVector_spec s p hB).2,kc_root s p hB,
      inner_zero_right,zero_mul]
  have he := ((minimum s p hz.1 hz.2).choose_spec.2.2 _).mp hu
  rw [(criticalVector_spec s p hB).1,one_smul] at he
  classical
  rw [groundVector,dite_eq_left hz,← he]

theorem groundOp_gap (s : Scales q R ε) (p : Profile ε ν)
    (hz : z ∈ rectangle q R) (x : Space ν) :
    gap q R / 2 * ‖x‖ ^ 2 ≤ ⟪x,groundOp s p z x⟫_ℝ + gap q R * ⟪e ν,x⟫_ℝ ^ 2 := by
  rw [groundOp,sub_apply,smul_apply,
    ContinuousLinearMap.id_apply,inner_sub_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,formOp_self]
  exact D_rank s p hz.1 hz.2 x

theorem groundVector_norm_le (s : Scales q R ε) (p : Profile ε ν)
    (hz : z ∈ rectangle q R) : ‖groundVector s p z‖ ≤ 2 := by
  obtain ⟨h₁,h₂⟩ := groundVector_spec s p hz
  have h := groundOp_gap s p hz (groundVector s p z)
  rw [h₁,h₂,inner_zero_right,one_pow,mul_one,zero_add] at h
  have hs : ‖groundVector s p z‖ ^ 2 ≤ 2 := by
    apply le_of_mul_le_mul_left _ s.gap_pos
    linarith only [h]
  nlinarith

private theorem m_difference_le (s : Scales q R ε) (p : Profile ε ν)
    (hz : z ∈ rectangle q R) (hw : w ∈ rectangle q R) :
    m ν q w.1 w.2 - m ν q z.1 z.2 ≤
      ‖formOp s p w.1 w.2 2 - formOp s p z.1 z.2 2‖ := by
  let f := groundVector s p z
  let A := formOp s p w.1 w.2 2 - formOp s p z.1 z.2 2
  have hf : 0 < ‖f‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (groundVector_ne s p hz))
  have hm := m_test s p hw.1.1 hw.2.1 (Lp.memLp f)
  rw [D,← formOp_self s p,mass_space] at hm
  have he : formOp s p z.1 z.2 2 f = m ν q z.1 z.2 • f :=
    sub_eq_zero.mp (groundVector_spec s p hz).2
  have hu : ⟪f,A f⟫_ℝ ≤ ‖A‖ * ‖f‖ ^ 2 :=
    (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (A.le_opNorm f)
      (norm_nonneg _)).trans_eq (by ring))
  unfold A at hu
  rw [sub_apply,inner_sub_right,he,real_inner_smul_right,
    real_inner_self_eq_norm_sq] at hu
  apply le_of_mul_le_mul_right _ hf
  linarith only [hm,hu]

theorem m_opNorm_bound (s : Scales q R ε) (p : Profile ε ν)
    (hz : z ∈ rectangle q R) (hw : w ∈ rectangle q R) :
    |m ν q w.1 w.2 - m ν q z.1 z.2| ≤
      ‖formOp s p w.1 w.2 2 - formOp s p z.1 z.2 2‖ := by
  rw [abs_sub_le_iff]
  exact ⟨m_difference_le s p hz hw,(m_difference_le s p hw hz).trans_eq (norm_sub_rev _ _)⟩

theorem m_joint_continuousOn (s : Scales q R ε) (p : Profile ε ν) :
    ContinuousOn (fun z : ℝ × ℝ => m ν q z.1 z.2) (rectangle q R) := by
  intro z hz
  have hD := (formOp_continuousOn s p (show (2:ℝ) ∈ Icc 0 2 by norm_num)).mono
    (show rectangle q R ⊆ {z : ℝ × ℝ | 0 ≤ z.1} from fun _ hw => hw.1.1)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_iff_norm_sub_tendsto_zero.mp (hD z hz)))
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [Real.norm_eq_abs]
  exact m_opNorm_bound s p hz hw

theorem groundOp_continuousOn (s : Scales q R ε) (p : Profile ε ν) :
    ContinuousOn (groundOp s p) (rectangle q R) := by
  have hD := (formOp_continuousOn s p (show (2:ℝ) ∈ Icc 0 2 by norm_num)).mono
    (show rectangle q R ⊆ {z : ℝ × ℝ | 0 ≤ z.1} from fun _ hw => hw.1.1)
  exact hD.sub ((m_joint_continuousOn s p).smul continuousOn_const)

theorem normalized_kernel_change {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T U : E →L[ℝ] E} {v w e : E} {γ : ℝ} (hγ : 0 < γ)
    (hgap : ∀ x : E, γ / 2 * ‖x‖ ^ 2 ≤ ⟪x,T x⟫_ℝ + γ * ⟪e,x⟫_ℝ ^ 2)
    (hv : ⟪e,v⟫_ℝ = 1 ∧ T v = 0) (hw : ⟪e,w⟫_ℝ = 1 ∧ U w = 0)
    (hn : ‖w‖ ≤ 2) : ‖w-v‖ ≤ 4 / γ * ‖U-T‖ := by
  have he : T (w-v) = (T-U) w := by
    change T (w-v) = T w - U w
    rw [map_sub,hv.2,hw.2]
  have hu := hgap (w-v)
  rw [he,inner_sub_right,hw.1,hv.1,sub_self,zero_pow (by decide : 2 ≠ 0),
    mul_zero,add_zero] at hu
  have hm := hu.trans ((real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (((T-U).le_opNorm w).trans
      (mul_le_mul_of_nonneg_left hn (norm_nonneg _))) (norm_nonneg _)))
  rw [norm_sub_rev U T,div_mul_eq_mul_div,le_div_iff₀ hγ]
  rcases (norm_nonneg (w-v)).eq_or_lt with hz|hp
  · rw [← hz,zero_mul]
    positivity
  apply le_of_mul_le_mul_left _ hp
  linarith only [hm]

theorem groundVector_continuousOn (s : Scales q R ε) (p : Profile ε ν) :
    ContinuousOn (groundVector s p) (rectangle q R) := by
  intro z hz
  have hd := tendsto_iff_norm_sub_tendsto_zero.mp (groundOp_continuousOn s p z hz)
  have ht : Tendsto (fun w => 4 / gap q R * ‖groundOp s p w - groundOp s p z‖)
      (𝓝[rectangle q R] z) (𝓝 0) := by
    simpa only [mul_zero] using hd.const_mul (4 / gap q R)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht)
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact normalized_kernel_change s.gap_pos (groundOp_gap s p hz) (groundVector_spec s p hz)
    (groundVector_spec s p hw) (groundVector_norm_le s p hw)

end GsqgSingular.Band
