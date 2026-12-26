/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.MonotoneBandNormalization
public import Mathlib.Analysis.Analytic.Within
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section

/-!
# Signed analytic continuation of the simple mode

At any positive cutoff, including zero shear, the active parameter
domain contains interior points in every neighbourhood. The identity
theorem continues the two vector equations and the pairing along
with the three analytic functions. Strict positivity above cutoff
forces the continued squared phase rate to be negative there.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace Topology
namespace GsqgSingular.Band

variable {q R ε : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] {z : ℝ × ℝ}

theorem activeBand_interior_near (s : Scales q R ε) (p : Profile ε ν)
    (hz : z ∈ activeBand ν q) {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 z) :
    ∃ w ∈ U, activeBand ν q ∈ 𝓝 w := by
  have h₁ : Tendsto (fun k : ℝ => (k,z.2)) (𝓝[<] z.1) (𝓝 z) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_id.prodMk continuous_const).tendsto z.1)
  obtain ⟨k,hk,hkU⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hz.1)).and
    (h₁.eventually (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hU)))).exists
  have h₂ : Tendsto (fun B : ℝ => (k,B)) (𝓝[>] z.2) (𝓝 (k,z.2)) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_const.prodMk continuous_id).tendsto z.2)
  have hc : Tendsto (kc ν q) (𝓝[>] z.2) (𝓝 (kc ν q z.2)) :=
    ((kc_contDiffOn s p).continuousOn z.2 hz.2.1).tendsto.mono_left
      (nhdsWithin_mono _ fun _ h => hz.2.1.trans (mem_Ioi.mp h).le)
  obtain ⟨B,hB,ht,hBU⟩ := ((eventually_mem_set.mpr (self_mem_nhdsWithin :
    Ioi z.2 ∈ 𝓝[>] z.2)).and ((hc.eventually (Ioi_mem_nhds
      (hk.2.trans_le hz.2.2))).and (h₂.eventually (mem_interior_iff_mem_nhds.mp hkU)))).exists
  exact ⟨(k,B),hBU,activeBand_mem_nhds s p hk.1 (hz.2.1.trans_lt hB) ht⟩

theorem activeBand_analytic_unique (s : Scales q R ε) (p : Profile ε ν)
    (hz : z ∈ activeBand ν q) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f g : ℝ × ℝ → E} (hf : AnalyticAt ℝ f z) (hg : AnalyticAt ℝ g z)
    (he : EqOn f g (activeBand ν q)) : f =ᶠ[𝓝 z] g := by
  obtain ⟨r,hr,ha⟩ := Metric.mem_nhds_iff.mp
    (hf.eventually_analyticAt.and hg.eventually_analyticAt)
  obtain ⟨w,hw,hw'⟩ := activeBand_interior_near s p hz (Metric.ball_mem_nhds z hr)
  have hf' : AnalyticOnNhd ℝ f (Metric.ball z r) := fun _ hx => (ha hx).1
  have hg' : AnalyticOnNhd ℝ g (Metric.ball z r) := fun _ hx => (ha hx).2
  have he' : f =ᶠ[𝓝 w] g := (eventually_mem_set.mpr hw').mono fun _ hx => he hx
  have he'' := hf'.eqOn_of_preconnected_of_eventuallyEq hg'
    (convex_ball z r).isPreconnected hw he'
  exact (eventually_mem_set.mpr (Metric.ball_mem_nhds z hr)).mono fun _ hx => he'' hx

structure SignedPhase (s : Scales q R ε) (p : Profile ε ν) (z : ℝ × ℝ)
    (t : ℝ) (x y : Space ν) : Prop where
  mean_pos : 0 < ⟪e ν,x⟫_ℝ
  pair : ⟪x,y⟫_ℝ = 1
  response : formOp s p z.1 z.2 0 y = x
  eqn : formOp s p z.1 z.2 2 x = (-t) • y

variable {s : Scales q R ε} {p : Profile ε ν} {t : ℝ} {x y : Space ν}

theorem Normalized.signed (h : Normalized ν q z.1 z.2 t x y)
    (s : Scales q R ε) (p : Profile ε ν) : SignedPhase s p z t x y := by
  refine ⟨h.mean_pos,h.pair,ext_inner_right ℝ fun u => ?_,ext_inner_right ℝ fun u => ?_⟩
  · rw [formOp_inner,h.response u]
  rw [formOp_inner,h.eqn,real_inner_smul_left]

theorem SignedPhase.neg_above (h : SignedPhase s p z t x y)
    (hB : 0 ≤ z.2) (hk : kc ν q z.2 < z.1) : t < 0 := by
  have hm := m_above s p hB hk
  have hx : x ≠ 0 := by
    intro he
    have := h.pair
    rw [he,inner_zero_left] at this
    exact zero_ne_one this
  have hd := m_test s p ((kc_nonneg _ _ _).trans hk.le) hB (Lp.memLp x)
  rw [mass_space,D,← formOp_self s p,h.eqn,real_inner_smul_right,h.pair,mul_one] at hd
  exact neg_pos.mp ((mul_pos hm (sq_pos_of_pos (norm_pos_iff.mpr hx))).trans_le hd)

/-- The identities hold on an open neighbourhood in both parameters.
The continuation agrees with the physical branch on the entire active set. -/
theorem phase_analytic_extension (s : Scales q R ε) (p : Profile ε ν)
    (hz : z ∈ activeBand ν q) :
    ∃ (T : ℝ × ℝ → ℝ) (X Y : ℝ × ℝ → Space ν),
      AnalyticAt ℝ T z ∧ AnalyticAt ℝ X z ∧ AnalyticAt ℝ Y z ∧
      (∀ w ∈ activeBand ν q, T w = tauSq ν q w.1 w.2 ∧
        X w = phaseXi s p w ∧ Y w = phaseEta s p w) ∧
      ∀ᶠ w in 𝓝 z, SignedPhase s p w (T w) (X w) (Y w) := by
  obtain ⟨T,_,et,ht⟩ := (tauSq_analyticOn s p z hz).exists_analyticAt
  obtain ⟨X,_,ex,hx⟩ := (phaseXi_analyticOn s p z hz).exists_analyticAt
  obtain ⟨Y,_,ey,hy⟩ := (phaseEta_analyticOn s p z hz).exists_analyticAt
  have he (w) (hw : w ∈ activeBand ν q) : T w = tauSq ν q w.1 w.2 ∧
      X w = phaseXi s p w ∧ Y w = phaseEta s p w :=
    ⟨(et (mem_insert_of_mem _ hw)).symm,(ex (mem_insert_of_mem _ hw)).symm,
      (ey (mem_insert_of_mem _ hw)).symm⟩
  have hh (w) (hw : w ∈ activeBand ν q) : SignedPhase s p w (T w) (X w) (Y w) := by
    rw [(he _ hw).1,(he _ hw).2.1,(he _ hw).2.2]
    exact (phase_normalized s p hw).signed s p
  have hm : ContinuousAt (fun w => ⟪e ν,X w⟫_ℝ) z :=
    (innerSL ℝ (e ν)).continuous.continuousAt.comp hx.continuousAt
  have hxy : AnalyticAt ℝ (fun w => ⟪X w,Y w⟫_ℝ) z :=
    ((Hilbert.J : Hilbert.Bilin (Space ν)).analyticAt_bilinear (X z,Y z)).comp₂ hx hy
  have hK : AnalyticAt ℝ (fun w => formOp s p w.1 w.2 0 (Y w)) z :=
    ((ContinuousLinearMap.id ℝ (Space ν →L[ℝ] Space ν)).analyticAt_bilinear
      (formOp s p z.1 z.2 0,Y z)).comp₂
      (formOp_joint_analyticAt s p ⟨le_rfl,by norm_num⟩ hz.1) hy
  have hD : AnalyticAt ℝ (fun w => formOp s p w.1 w.2 2 (X w)) z :=
    ((ContinuousLinearMap.id ℝ (Space ν →L[ℝ] Space ν)).analyticAt_bilinear
      (formOp s p z.1 z.2 2,X z)).comp₂
      (formOp_joint_analyticAt s p ⟨by norm_num,le_rfl⟩ hz.1) hx
  refine ⟨T,X,Y,ht,hx,hy,he,?_⟩
  filter_upwards [hm.tendsto.eventually (Ioi_mem_nhds (hh _ hz).mean_pos),
    activeBand_analytic_unique s p hz hxy (analyticAt_const (v := (1:ℝ)))
      (fun _ hw => (hh _ hw).pair),
    activeBand_analytic_unique s p hz hK hx (fun _ hw => (hh _ hw).response),
    activeBand_analytic_unique s p hz hD (ht.neg.smul hy) (fun _ hw => (hh _ hw).eqn)]
    with w h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

end GsqgSingular.Band
