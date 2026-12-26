/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszRowTaylor
public import GsqgSingular.GraphLevelProfile

@[expose] public section

/-!
# The coefficient of a symmetric pair of shear images
-/

noncomputable section
open Set MeasureTheory Real Filter
namespace GsqgSingular.Riesz
open Band (Profile Bump density U d base)

variable {q r x y z ε : ℝ} {φ : ℝ → ℝ} {ν : Measure ℝ}

theorem rowSum_base (q : ℝ) (hr : 10 < r) (hx : |x| ≤ 5) :
    base q |r+x| + base q |x-r| = d q * rowSum q r x := by
  have hp : 0 < r+x := by linarith [(abs_le.mp hx).1]
  have hm : 0 < r-x := by linarith [(abs_le.mp hx).2]
  rw [abs_of_pos hp,abs_sub_comm,abs_of_pos hm,Band.base_eq hp,Band.base_eq hm,
    rowSum,rpow_neg hp.le,rpow_neg hm.le,mul_add,div_eq_mul_inv,div_eq_mul_inv]

theorem pair_row (hr : 10 < r) (hm : |y-z| ≤ 5) (hp : |y+z| ≤ 5) (q : ℝ) :
    pair q z (y+r) + pair q z (y-r) = d q * (rowSum q r (y-z) - rowSum q r (y+z)) := by
  rw [mul_sub,← rowSum_base q hr hm,← rowSum_base q hr hp,pair,pair]
  rw [show y+r-z = r+(y-z) by ring,show y+r+z = r+(y+z) by ring,
    show y-r-z = y-z-r by ring,show y-r+z = y+z-r by ring]
  ring

theorem pair_row_expansion (hq : q ∈ Ioo (0:ℝ) 1) (hr : 10 < r)
    (hm : |y-z| ≤ 5) (hp : |y+z| ≤ 5) :
    |pair q z (y+r) + pair q z (y-r) + (4*d q*q*(q+1)*y*r^(-(q+2)))*z| ≤
      2*d q*rowPrice q*r^(-(q+4)) := by
  have h₁ := abs_le.mp (row_quadratic hq.1 hr hm)
  have h₂ := abs_le.mp (row_quadratic hq.1 hr hp)
  have hd := (Band.d_pos hq).le
  rw [pair_row hr hm hp,abs_le]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left h₁.1 hd,
    mul_le_mul_of_nonneg_left h₁.2 hd,mul_le_mul_of_nonneg_left h₂.1 hd,
    mul_le_mul_of_nonneg_left h₂.2 hd]

def firstMoment (ν : Measure ℝ) := 2 * ∫ z, z ∂ν

theorem moment_integrable [IsProbabilityMeasure ν] (p : Profile ε ν) :
    Integrable (fun z => z) ν := by
  rw [← Measure.restrict_eq_self_of_ae_mem p.strip]
  exact continuous_id.continuousOn.integrableOn_compact isCompact_Icc

theorem firstMoment_pos [IsProbabilityMeasure ν] (he : ε ≤ 1/4) (p : Profile ε ν) :
    0 < firstMoment ν := by
  have hh : (fun _ : ℝ => (1/2:ℝ)) ≤ᵐ[ν] (fun z => z) := by
    filter_upwards [p.strip] with z hz
    change 1-ε ≤ z ∧ z ≤ 1+ε at hz
    linarith
  have h := integral_mono_ae (integrable_const _) (moment_integrable p) hh
  simp only [integral_const,probReal_univ,one_smul] at h
  rw [firstMoment]
  linarith

theorem firstMoment_signed (p : Bump ε φ) :
    firstMoment (density φ) = ∫ z, z * GraphLevel.signedDensity φ z := by
  let _ := p.probability
  let f (z : ℝ) := φ z ^ 2 * z
  have hm : Measurable (fun z => ENNReal.ofReal (φ z ^ 2)) :=
    (p.smooth.continuous.pow 2).measurable.ennreal_ofReal
  have hi : Integrable f := by
    have h := moment_integrable p.profile
    rw [density,integrable_withDensity_iff_integrable_smul'
      hm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul] using h
  have ht : (∫ z, z ∂density φ) = ∫ z, f z := by
    rw [density,integral_withDensity_eq_integral_toReal_smul
      hm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,f]
  have he (z : ℝ) : z * GraphLevel.signedDensity φ z = f z + f (-z) := by
    unfold GraphLevel.signedDensity f
    ring
  simp_rw [firstMoment,ht,he]
  rw [integral_add hi hi.comp_neg,integral_neg_eq_self f volume,two_mul]

theorem shear_pair_expansion [IsProbabilityMeasure ν] (hq : q ∈ Ioo (0:ℝ) 1)
    (he : ε ≤ 1/4) (p : Profile ε ν) (hr : 10 < r) (hy : |y| < 7/2) :
    |U ν q (y+r) + U ν q (y-r) + 2*d q*q*(q+1)*firstMoment ν*y*r^(-(q+2))| ≤
      2*d q*rowPrice q*r^(-(q+4)) := by
  let C := 4*d q*q*(q+1)*y*r^(-(q+2))
  have h : ∀ᵐ z ∂ν, ‖pair q z (y+r) + pair q z (y-r) + C*z‖ ≤
      2*d q*rowPrice q*r^(-(q+4)) := by
    filter_upwards [p.strip] with z hz
    obtain ⟨hm,hp⟩ := pair_window he hy hz
    exact (Real.norm_eq_abs _).trans_le (pair_row_expansion hq hr hm hp)
  have hl := U_pair_integrable hq p (y+r)
  have hh := U_pair_integrable hq p (y-r)
  have hs := norm_integral_le_of_norm_le_const h
  have hi : Integrable (fun z => pair q z (y+r) + pair q z (y-r)) ν := hl.add hh
  rw [integral_add hi ((moment_integrable p).const_mul C),integral_add hl hh,
    integral_const_mul,Real.norm_eq_abs,probReal_univ,mul_one] at hs
  rw [show 2*d q*q*(q+1)*firstMoment ν*y*r^(-(q+2)) = C * ∫ z, z ∂ν by
    unfold C firstMoment; ring]
  exact hs

end GsqgSingular.Riesz
