/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.MonotoneBandGround
public import GsqgSingular.MonotoneBandPencil
public import GsqgSingular.MonotoneBandAnalytic

@[expose] public section

/-!
# Analyticity of the ground eigenpair

Apply the analytic pencil theorem with the second operator equal to
minus the identity. At zero frequency the dependence on shear remains
analytic. The normalization agrees with the critical curve.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace Topology
namespace GsqgSingular.Band

variable {q R ε k B : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
  {z : ℝ × ℝ}

theorem groundVector_eigen (s : Scales q R ε) (p : Profile ε ν) (hz : z ∈ rectangle q R) :
    formOp s p z.1 z.2 2 (groundVector s p z) = m ν q z.1 z.2 • groundVector s p z :=
  sub_eq_zero.mp (groundVector_spec s p hz).2

theorem groundVector_inner (s : Scales q R ε) (p : Profile ε ν) (hz : z ∈ rectangle q R)
    (v : Space ν) :
    ⟪groundVector s p z,formOp s p z.1 z.2 2 v⟫_ℝ =
      m ν q z.1 z.2 * ⟪groundVector s p z,v⟫_ℝ := by
  have hs : ⟪formOp s p z.1 z.2 2 (groundVector s p z),v⟫_ℝ =
      ⟪groundVector s p z,formOp s p z.1 z.2 2 v⟫_ℝ := formOp_symmetric s p _ _ _ _ _
  rw [← hs,groundVector_eigen s p hz,real_inner_smul_left]

private theorem ground_analytic_path {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (s : Scales q R ε) (p : Profile ε ν) {U : Set X} {y : X}
    (z : X → ℝ × ℝ) (hy : y ∈ U) (hc : ContinuousWithinAt z U y)
    (hz : MapsTo z U (rectangle q R))
    (hA : AnalyticAt ℝ (fun x => formOp s p (z x).1 (z x).2 2) y) :
    AnalyticWithinAt ℝ (fun x => m ν q (z x).1 (z x).2) U y ∧
    AnalyticWithinAt ℝ (fun x => groundVector s p (z x)) U y := by
  let H (_ : X) := -(ContinuousLinearMap.id ℝ (Space ν))
  let A (x : X) := formOp s p (z x).1 (z x).2 2
  let M (x : X) := m ν q (z x).1 (z x).2
  let V (x : X) := groundVector s p (z x)
  have he (x : X) : A x + M x • H x = groundOp s p (z x) := by
    unfold A M H groundOp
    rw [smul_neg,sub_eq_add_neg]
  have hM : ContinuousWithinAt M U y :=
    (m_joint_continuousOn s p (z y) (hz hy)).comp hc hz
  have hV : ContinuousWithinAt V U y :=
    (groundVector_continuousOn s p (z y) (hz hy)).comp hc hz
  refine analytic_simple_pencil (H := H) (A := A) (e := e ν) hy hM hV hA analyticAt_const
    ?_ ?_ ?_ s.gap_pos (half_pos s.gap_pos) ?_
  · intro x hx
    rw [he]
    exact groundVector_spec s p (hz hx)
  · intro x
    rw [he]
    change ⟪groundVector s p (z y), formOp s p (z y).1 (z y).2 2 x -
      m ν q (z y).1 (z y).2 • x⟫_ℝ = 0
    rw [inner_sub_right,groundVector_inner s p (hz hy),real_inner_smul_right,sub_self]
  · change ⟪V y,-V y⟫_ℝ ≠ 0
    rw [inner_neg_right,real_inner_self_eq_norm_sq]
    exact neg_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr (groundVector_ne s p (hz hy))))
  · intro x
    rw [he]
    exact groundOp_gap s p (hz hy) x

theorem ground_analyticWithinAt (s : Scales q R ε) (p : Profile ε ν)
    (hz : z ∈ rectangle q R) (hk : 0 < z.1) :
    AnalyticWithinAt ℝ (fun w : ℝ × ℝ => m ν q w.1 w.2) (rectangle q R) z ∧
    AnalyticWithinAt ℝ (groundVector s p) (rectangle q R) z :=
  ground_analytic_path s p id hz continuousWithinAt_id (fun _ h => h)
    (formOp_joint_analyticAt s p ⟨by norm_num,le_rfl⟩ hk)

theorem m_analyticOn (s : Scales q R ε) (p : Profile ε ν) :
    AnalyticOn ℝ (fun w : ℝ × ℝ => m ν q w.1 w.2)
      ((Ioc 0 R) ×ˢ (Icc 0 (4 * d q))) := by
  have h : (Ioc 0 R) ×ˢ (Icc 0 (4 * d q)) ⊆ rectangle q R :=
    fun _ hw => ⟨⟨hw.1.1.le,hw.1.2⟩,hw.2⟩
  exact fun _ hw => (ground_analyticWithinAt s p (h hw) hw.1.1).1.mono h

theorem groundVector_analyticOn (s : Scales q R ε) (p : Profile ε ν) :
    AnalyticOn ℝ (groundVector s p) ((Ioc 0 R) ×ˢ (Icc 0 (4 * d q))) := by
  have h : (Ioc 0 R) ×ˢ (Icc 0 (4 * d q)) ⊆ rectangle q R :=
    fun _ hw => ⟨⟨hw.1.1.le,hw.1.2⟩,hw.2⟩
  exact fun _ hw => (ground_analyticWithinAt s p (h hw) hw.1.1).2.mono h

theorem ground_shear_analyticWithinAt (s : Scales q R ε) (p : Profile ε ν)
    (hk : k ∈ Icc 0 R) (hB : B ∈ Icc 0 (4 * d q)) :
    AnalyticWithinAt ℝ (fun b => m ν q k b) (Icc 0 (4 * d q)) B ∧
    AnalyticWithinAt ℝ (fun b => groundVector s p (k,b)) (Icc 0 (4 * d q)) B := by
  have ha : AnalyticAt ℝ (fun b => formOp s p k b 2) B := by
    have h : AnalyticAt ℝ (fun b => formOp s p k 0 2 + b • shearOp s p) B :=
      analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    exact h.congr (Eventually.of_forall fun b => (formOp_shear s p k b 2).symm)
  exact ground_analytic_path s p (fun b => (k,b)) hB
    (continuousWithinAt_const.prodMk continuousWithinAt_id) (fun _ hb => ⟨hk,hb⟩) ha

end GsqgSingular.Band
