/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.MonotoneBandSmall

@[expose] public section

/-!
# Pointwise bounds for the ground vector

Shift the even block by its lowest eigenvalue and add the rank-one
term from the gap. This operator satisfies a maximum principle. The
constant row then gives lower and upper barriers for the mean-one
vector throughout the rectangle, including zero frequency.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace
namespace GsqgSingular.Band

variable {q R ε B : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
  {z : ℝ × ℝ} {x y : Space ν}

theorem reflectedOp_positive (s : Scales q R ε) (p : Profile ε ν) (k : ℝ)
    (hx : 0 ≤ x) : 0 ≤ reflectedOp s p k x := by
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [p.strip,reflectedOp_ae s p k x] with u hu he
  rw [he]
  refine integral_nonneg_of_ae ?_
  filter_upwards [p.strip,(Lp.coeFn_nonneg _).mpr hx] with v hv hv'
  exact mul_nonneg (G_nonneg s.exponent k (by linarith [(s.point hu).1,(s.point hv).1])) hv'

def groundShift (s : Scales q R ε) (p : Profile ε ν) (z : ℝ × ℝ) :=
  groundOp s p z + gap q R • (innerSL ℝ (e ν)).smulRight (e ν)

theorem groundShift_apply (s : Scales q R ε) (p : Profile ε ν) (z : ℝ × ℝ) (x : Space ν) :
    groundShift s p z x = groundOp s p z x + (gap q R * ⟪e ν,x⟫_ℝ) • e ν := by
  rw [mul_smul]
  rfl

theorem groundShift_ae (s : Scales q R ε) (p : Profile ε ν) (z : ℝ × ℝ) (x : Space ν) :
    ∀ᵐ u ∂ν, groundShift s p z x u = liftK s p z.1 z.2 (gap q R) x u -
      2 * reflectedOp s p z.1 x u - m ν q z.1 z.2 * x u := by
  let T := liftK s p z.1 z.2 (gap q R)
  let C := reflectedOp s p z.1
  let M := m ν q z.1 z.2
  have he : groundShift s p z x = T x - (2:ℝ) • C x - M • x := by
    have hh := congrArg (fun A : Space ν →L[ℝ] Space ν => A x) (reflectedOp_eq s p z.1 z.2)
    change formOp s p z.1 z.2 0 x - formOp s p z.1 z.2 2 x = (2:ℝ) • C x at hh
    unfold T M
    rw [groundShift_apply,liftK_apply,← hh,groundOp,sub_apply,smul_apply,
      ContinuousLinearMap.id_apply]
    abel
  rw [he]
  filter_upwards [Lp.coeFn_sub (T x - (2:ℝ) • C x) (M • x),Lp.coeFn_sub (T x) ((2:ℝ) • C x),
    Lp.coeFn_smul (2:ℝ) (C x),Lp.coeFn_smul M x] with u h₁ h₂ h₃ h₄
  rw [h₁,Pi.sub_apply,h₂,Pi.sub_apply,h₃,h₄,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul]

theorem groundShift_zero (s : Scales q R ε) (p : Profile ε ν)
    (hz : z ∈ rectangle q R) (hx : 0 ≤ x) :
    ∀ᵐ u ∂ν, x u = 0 → groundShift s p z x u ≤ 0 := by
  have h := liftK_contact s p hz.1 z.2 le_rfl hx
  rw [map_zero] at h
  filter_upwards [h,groundShift_ae s p z x,(Lp.coeFn_nonneg _).mpr
    (reflectedOp_positive s p z.1 hx),Lp.coeFn_zero ℝ 2 ν] with u hu he hc h₀
  intro hv
  rw [he,hv,mul_zero,sub_zero]
  rw [h₀] at hu
  exact sub_nonpos.mpr ((hu hv.symm).trans (mul_nonneg zero_le_two hc))

theorem groundShift_compare (s : Scales q R ε) (p : Profile ε ν)
    (hz : z ∈ rectangle q R) (h : groundShift s p z x ≤ groundShift s p z y) :
    x ≤ y := by
  let A := groundShift s p z
  let w := x-y
  let u := w ⊔ 0
  have hw : A w ≤ 0 := by unfold A w; rw [map_sub]; exact sub_nonpos.mpr h
  have hu : 0 ≤ u := le_sup_right
  have hv : 0 ≤ u-w := sub_nonneg.mpr le_sup_left
  have ha : A u ≤ 0 := by
    have h₁ := groundShift_zero s p hz hu
    have h₂ := groundShift_zero s p hz hv
    rw [map_sub] at h₂
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [h₁,h₂,Lp.coeFn_sub u w,Lp.coeFn_sub (A u) (A w),Lp.coeFn_sup w 0,
      Lp.coeFn_zero ℝ 2 ν,(Lp.coeFn_le _ _).mpr hw] with t h₁' h₂' h₃ h₄ h₅ h₀ hw'
    rw [h₀] at hw' ⊢
    change u t = _ at h₅
    rw [Pi.sup_apply,h₀,Pi.zero_apply] at h₅
    rcases le_total (w t) 0 with ht|ht
    · exact h₁' (h₅.trans (sup_eq_right.mpr ht))
    have he : (u-w) t = 0 := by rw [h₃,Pi.sub_apply,h₅,sup_eq_left.mpr ht,sub_self]
    have he' : (A u - A w) t ≤ 0 := h₂' he
    rw [h₄,Pi.sub_apply] at he'
    exact (sub_nonpos.mp he').trans hw'
  have hi := inner_mono_space hu ha
  unfold A at hi
  rw [groundShift_apply,inner_add_right,real_inner_smul_right,real_inner_comm (e ν) u,
    inner_zero_right] at hi
  have hn : ‖u‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right
    (by linarith only [hi,groundOp_gap s p hz u] : gap q R/2 * ‖u‖ ^ 2 ≤ 0)
    (half_pos s.gap_pos)
  have he : u = 0 := norm_eq_zero.mp (by nlinarith only [hn])
  exact sub_nonpos.mp (le_trans le_sup_left he.le)

theorem groundShift_e_bounds (s : Scales q R ε) (p : Profile ε ν)
    (hz : z ∈ rectangle q R) :
    ∀ᵐ u ∂ν, groundShift s p z (e ν) u ∈ Icc (gap q R / 2) (2 * gap q R) := by
  have hen : ‖e ν‖ = 1 := by
    have h := e_inner_self ν
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (e ν)]
  filter_upwards [groundShift_ae s p z (e ν),e_ae ν,p.strip,liftK_e_ae s p hz.1 hz.2.1
    (gap q R),reflectedOp_bound s p z.1 (e ν)] with u h he hu hg hc
  rw [h,he,hg,mul_one]
  rw [hen,mul_one,abs_le] at hc
  have h₁ : 0 ≤ Klo q R z.1 z.2 := by
    have := oddLow_pos s.exponent s.Rpos
    have := hz.2.1
    unfold Klo
    positivity
  have h₂ := h₁.trans (bandGamma_bounds s p hz.1 hz.2.1 hu).1
  constructor
  · linarith only [h₂,hc.2,s.tall,m_upper s p hz.1 hz.2]
  linarith only [hc.1,s.fourteen,d_pos s.exponent,gamma_gap_bound s p hz.1 hz.2 hu,
    m_lower s p hz.1.1 hz.2.1,hz.2.1]

theorem groundVector_bounds (s : Scales q R ε) (p : Profile ε ν)
    (hz : z ∈ rectangle q R) :
    ∀ᵐ u ∂ν, groundVector s p z u ∈ Icc (1/2:ℝ) 2 := by
  have h : groundShift s p z (groundVector s p z) = gap q R • e ν := by
    obtain ⟨he,hg⟩ := groundVector_spec s p hz
    rw [groundShift_apply,he,hg,mul_one,zero_add]
  have hl : (1/2:ℝ) • e ν ≤ groundVector s p z := by
    apply groundShift_compare s p hz
    rw [map_smul,h]
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [groundShift_e_bounds s p hz,e_ae ν,Lp.coeFn_smul (gap q R) (e ν),
      Lp.coeFn_smul (1/2:ℝ) (groundShift s p z (e ν))] with u hu he hs ht
    rw [ht,hs,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,he,mul_one]
    linarith only [hu.2]
  have hh : groundVector s p z ≤ (2:ℝ) • e ν := by
    apply groundShift_compare s p hz
    rw [map_smul,h]
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [groundShift_e_bounds s p hz,e_ae ν,Lp.coeFn_smul (gap q R) (e ν),
      Lp.coeFn_smul (2:ℝ) (groundShift s p z (e ν))] with u hu he hs ht
    rw [ht,hs,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,he,mul_one]
    linarith only [hu.1]
  filter_upwards [(Lp.coeFn_le _ _).mpr hl,(Lp.coeFn_le _ _).mpr hh,e_ae ν,
    Lp.coeFn_smul (1/2:ℝ) (e ν),Lp.coeFn_smul (2:ℝ) (e ν)] with u hl' hh' he h₁ h₂
  rw [h₁,Pi.smul_apply,smul_eq_mul,he,mul_one] at hl'
  rw [h₂,Pi.smul_apply,smul_eq_mul,he,mul_one] at hh'
  exact ⟨hl',hh'⟩

theorem criticalVector_bounds (s : Scales q R ε) (p : Profile ε ν)
    (hB : B ∈ Icc 0 (Bstar ν q)) :
    ∀ᵐ u ∂ν, criticalVector s p B u ∈ Icc (1/2:ℝ) 2 := by
  rw [← groundVector_eq_critical s p hB]
  exact groundVector_bounds s p ⟨⟨kc_nonneg _ _ _,(kc_lt s p hB.1).le⟩,shear_range s p hB⟩

end GsqgSingular.Band
