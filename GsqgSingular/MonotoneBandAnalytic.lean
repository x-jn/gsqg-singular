/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.MonotoneBandSeries
public import GsqgSingular.MonotoneBandDeriv
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section

/-!
# Analyticity in operator norm at positive frequency

The heat expansion defines a sequence of uniformly bounded symmetric
operators by polarization. Summing them in operator norm and testing
against pairs of vectors identifies the series with the original
operator difference.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace Topology NNReal ENNReal
namespace GsqgSingular.Band

variable {q R ε k h u η : ℝ} {ν : Measure ℝ}

private theorem integral_poly_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {x y z w : X → ℝ} {t : ℝ} (hx : Integrable x μ) (hy : Integrable y μ)
    (hz : Integrable z μ)
    (he : ∀ᵐ u ∂μ, w u = x u + t * (z u - x u - y u) + t ^ 2 * y u) :
    ∫ u, w u ∂μ = (∫ u, x u ∂μ) + t *
      ((∫ u, z u ∂μ) - (∫ u, x u ∂μ) - (∫ u, y u ∂μ)) + t ^ 2 * ∫ u, y u ∂μ := by
  have hw := (hz.sub' hx).sub' hy
  have hh : Integrable (fun u => x u + t * (z u - x u - y u)) μ := hx.add (hw.const_mul t)
  rw [integral_congr_ae he,integral_add hh (hy.const_mul _),integral_add hx (hw.const_mul t),
    integral_const_mul,integral_const_mul,integral_sub (hz.sub' hx) hy,integral_sub hz hx]

variable [IsProbabilityMeasure ν]

theorem gaussForm_poly (hu : 0 < u) (hη : η ∈ Icc (0:ℝ) 2) :
    Hilbert.Poly (fun x : Space ν => gaussForm ν u η x) := by
  intro v w t
  refine integral_poly_ae (t := t)
    (w := fun z => reflectedGauss u η z * cross (v + t • w : Space ν) z)
    (gauss_integrable (Lp.memLp v) hu hη) (gauss_integrable (Lp.memLp w) hu hη)
    (gauss_integrable (Lp.memLp (v+w)) hu hη) ?_
  have h : ⇑(v + t • w) =ᵐ[ν] (⇑v + t • ⇑w) := by
    filter_upwards [Lp.coeFn_add v (t • w),Lp.coeFn_smul t w] with z hz ht
    simp only [hz,Pi.add_apply,Pi.smul_apply,ht]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp h,
    Measure.quasiMeasurePreserving_snd.ae_eq_comp h,
    Measure.quasiMeasurePreserving_fst.ae_eq_comp (Lp.coeFn_add v w),
    Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_add v w)] with z h₁ h₂ h₃ h₄
  simp only [Function.comp_apply] at h₁ h₂ h₃ h₄
  simp only [cross,h₁,h₂,h₃,h₄,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem formCoeff_poly (s : Scales q R ε) (p : Profile ε ν) (hη : η ∈ Icc (0:ℝ) 2)
    (k : ℝ) (n : ℕ) : Hilbert.Poly (fun v : Space ν => formCoeff ν q k η n v) := by
  intro v w t
  have h := integral_poly_ae (t := t)
    (w := fun u => heatCoeff q k n u * gaussForm ν u η (v + t • w : Space ν))
    (formCoeff_integrable s p (Lp.memLp v) hη k n)
    (formCoeff_integrable s p (Lp.memLp w) hη k n)
    (formCoeff_integrable s p (Lp.memLp (v+w)) hη k n) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hg := gaussForm_poly (mem_Ioi.mp hu) hη v w t
      dsimp only at hg
      rw [hg]
      ring)
  dsimp only [formCoeff]
  rw [h]
  ring

theorem exists_operatorCoeff (s : Scales q R ε) (p : Profile ε ν) (hη : η ∈ Icc (0:ℝ) 2)
    (k : ℝ) (n : ℕ) :
    ∃ T : Space ν →L[ℝ] Space ν, ‖T‖ ≤ 2 * L q k 0 ∧
      ∀ v w : Space ν, ⟪T v,w⟫_ℝ =
        Hilbert.polar (fun z : Space ν => formCoeff ν q k η n z) v w := by
  let Q (z : Space ν) := formCoeff ν q k η n z
  have hb (x : Space ν) : |Q x| ≤ 2 * L q k 0 * ‖x‖ ^ 2 := by
    rw [← mass_space]
    exact formCoeff_bound s p (Lp.memLp x) hη k n
  obtain ⟨A,hs,hA⟩ := (formCoeff_poly s p hη k n).represent hb
  let T := InnerProductSpace.continuousLinearMapOfBilin (𝕜 := ℝ) A
  have he (v w : Space ν) : ⟪T v,w⟫_ℝ = Hilbert.polar Q v w := by
    dsimp only [T,Q,Hilbert.polar]
    rw [InnerProductSpace.continuousLinearMapOfBilin_apply,← hA,← hA,← hA,
      map_add A v w,add_apply,map_add,map_add,hs w v]
    ring
  refine ⟨T, ?_, he⟩
  refine ContinuousLinearMap.opNorm_le_of_re_inner_le
    (mul_nonneg (by norm_num) (L_nonneg s.exponent k 0)) fun v w hv hw => ?_
  change ⟪T v,w⟫_ℝ ≤ _
  rw [he]
  refine (le_abs_self _).trans ?_
  simpa only [Real.norm_eq_abs,hv,hw,mul_one] using
    (formCoeff_poly s p hη k n).polar_bound hb v w

private theorem weakCoeff_hasSum (s : Scales q R ε) (p : Profile ε ν)
    (hη : η ∈ Icc (0:ℝ) 2) (k B : ℝ) (hh : |h| ≤ 1) (v w : Space ν) :
    HasSum (fun n : ℕ => h ^ n * Hilbert.polar (fun z : Space ν => formCoeff ν q k η n z) v w)
      (weak ν q k B η v w - weak ν q (√(1-h) * k) B η v w) := by
  have hs (z : Space ν) := formCoeff_hasSum s p (Lp.memLp z) hη k B hh
  have hh' := (((hs (v+w)).sub (hs v)).sub (hs w)).div_const 2
  have he : weak ν q k B η v w - weak ν q (√(1-h) * k) B η v w =
      ((form ν q k B η (v+w : Space ν) - form ν q (√(1-h) * k) B η (v+w : Space ν)) -
       (form ν q k B η v - form ν q (√(1-h) * k) B η v) -
       (form ν q k B η w - form ν q (√(1-h) * k) B η w)) / 2 := by
    dsimp only [weak,Hilbert.polar]
    ring
  rw [he]
  refine hh'.congr_fun fun n => ?_
  dsimp only [Hilbert.polar]
  ring

private theorem analyticAt_of_weak_series {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (A : ℝ → E →L[ℝ] E)
    (T : ℕ → E →L[ℝ] E) {C : ℝ} (hb : ∀ n, ‖T n‖ ≤ C)
    (hs : ∀ h : ℝ, |h| < 1 → ∀ v w : E,
      HasSum (fun n : ℕ => h ^ n * ⟪T n v,w⟫_ℝ) ⟪A h v,w⟫_ℝ) :
    AnalyticAt ℝ A 0 := by
  let P : FormalMultilinearSeries ℝ ℝ (E →L[ℝ] E) :=
    fun n => ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (T n)
  have hr : 1 ≤ P.radius := by
    have hr' := P.le_radius_of_bound C (r := 1) (fun n => by
      simpa only [P,NNReal.coe_one,one_pow,mul_one,ContinuousMultilinearMap.norm_mkPiRing]
        using hb n)
    simpa only [ENNReal.coe_one] using hr'
  refine ⟨P,1,hr,one_pos,?_⟩
  intro h hh
  have hP := P.hasSum (Metric.eball_subset_eball hr hh)
  simp only [Metric.mem_eball,edist_dist,dist_zero_right,ENNReal.ofReal_lt_one,
    Real.norm_eq_abs] at hh
  suffices he : P.sum h = A h by rwa [zero_add,← he]
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_right ℝ
  intro w
  let φ : (E →L[ℝ] E) →L[ℝ] ℝ := (innerSL ℝ w).comp (ContinuousLinearMap.apply ℝ E v)
  have he (S : E →L[ℝ] E) : φ S = ⟪S v,w⟫_ℝ := real_inner_comm _ _
  have ht := φ.hasSum hP
  rw [he] at ht
  apply HasSum.unique _ (hs h hh v w)
  refine ht.congr_fun fun n => ?_
  simp only [P,ContinuousMultilinearMap.mkPiRing_apply,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,he,smul_apply,real_inner_smul_left]

/-- The expansion has radius at least one in the relative change of squared frequency. -/
theorem formOp_relative_analyticAt (s : Scales q R ε) (p : Profile ε ν)
    (hη : η ∈ Icc (0:ℝ) 2) (k B : ℝ) :
    AnalyticAt ℝ (fun h : ℝ => formOp s p k B η - formOp s p (√(1-h) * k) B η) 0 := by
  choose T hb he using exists_operatorCoeff s p hη k
  refine analyticAt_of_weak_series _ T hb fun h hh v w => ?_
  change HasSum _ ⟪formOp s p k B η v - formOp s p (√(1-h) * k) B η v,w⟫_ℝ
  rw [inner_sub_left,formOp_inner,formOp_inner]
  refine (weakCoeff_hasSum s p hη k B hh.le v w).congr_fun fun n => ?_
  rw [he]

theorem formOp_analyticAt (s : Scales q R ε) (p : Profile ε ν)
    (hη : η ∈ Icc (0:ℝ) 2) (hk : 0 < k) (B : ℝ) :
    AnalyticAt ℝ (fun z => formOp s p z B η) k := by
  let g (z : ℝ) := 1 - (z * k⁻¹) ^ 2
  have hg : AnalyticAt ℝ g k := analyticAt_const.sub ((analyticAt_id.mul analyticAt_const).pow 2)
  have he : g k = 0 := by simp [g,hk.ne']
  have ht := (formOp_relative_analyticAt s p hη k B).comp_of_eq hg he
  refine ((analyticAt_const (v := formOp s p k B η)).sub ht).congr ?_
  filter_upwards [Ioi_mem_nhds hk] with z hz
  have hz' := mem_Ioi.mp hz
  simp only [Function.comp_apply,Pi.sub_apply,g,sub_sub_cancel,
    sqrt_sq (mul_nonneg hz'.le (inv_nonneg.mpr hk.le)),mul_assoc,
    inv_mul_cancel₀ hk.ne',mul_one]

theorem formOp_joint_analyticAt (s : Scales q R ε) (p : Profile ε ν)
    (hη : η ∈ Icc (0:ℝ) 2) {z : ℝ × ℝ} (hz : 0 < z.1) :
    AnalyticAt ℝ (fun w : ℝ × ℝ => formOp s p w.1 w.2 η) z := by
  have hk : AnalyticAt ℝ (fun w : ℝ × ℝ => formOp s p w.1 0 η) z :=
    (formOp_analyticAt s p hη hz 0).comp (f := Prod.fst)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _)
  have hb : AnalyticAt ℝ (fun w : ℝ × ℝ => w.2 • shearOp s p) z :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).smul analyticAt_const
  exact (hk.add hb).congr (Eventually.of_forall fun w => (formOp_shear s p w.1 w.2 η).symm)

end GsqgSingular.Band
