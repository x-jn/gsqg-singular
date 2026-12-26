module

public import GsqgSingular.PropagatorDensity

@[expose] public section

/-! # Energy control of the product at order zero

The factor in front of the energy is the square root of the absolute
mass of the signed profile. The two reflected bumps give the uniform
coefficient √2 in ev:cut.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set MeasureTheory Filter Horizontal Horizontal.VerticalJet
open GraphKernel (ProfileJet tau value_measurable weighted_integrable)
open scoped Real

variable {ε Q : ℝ} {M : ℕ} {p : ℝ → ℂ} {φ : ℝ → ℝ}

theorem profileProduct_support (hp : ProfileJet ε M p Q)
    (u : Jet (domain ε) M) (t : ℝ) (ht : t ∉ domain ε) : profileProduct p u t = 0 := by
  rw [profileProduct,hp.support _ ht,zero_mul]

theorem profile_integrable (hp : ProfileJet ε M p Q) : Integrable p volume := by
  refine hp.regular.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact
      (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace (domain ε))) ?_)
  exact fun t ht => by_contra fun hn => ht (hp.support t hn)

theorem profileProduct_integrable (hp : ProfileJet ε M p Q)
    (h₀ : 0 < ε) (hε : ε ≤ 1/10) (u : Jet (domain ε) M) :
    Integrable (profileProduct p u) volume := by
  refine (profileProduct_regular hp h₀ hε u).1.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact
      (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace (domain ε))) ?_)
  exact fun t ht => by_contra fun hn => ht (profileProduct_support hp u t hn)

theorem profileProduct_L1 (hp : ProfileJet ε M p Q) (u : Jet (domain ε) M) :
    (∫ t, ‖profileProduct p u t‖) ≤ √(∫ t, ‖p t‖) * tau p (value 0 u) := by
  let W (t : ℝ) := √‖p t‖
  have hc : Continuous W := hp.regular.continuous.norm.sqrt
  have hn : ∀ t, 0 ≤ W t := fun _ => Real.sqrt_nonneg _
  have hW : MemLp W (ENNReal.ofReal 2) volume := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr ?_
    simpa only [W,Real.sq_sqrt (norm_nonneg _)] using (profile_integrable hp).norm
  have hW' : MemLp (fun t => W t * ‖value 0 u t‖) (ENNReal.ofReal 2) volume := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    refine (memLp_two_iff_integrable_sq
      (hc.measurable.mul (value_measurable 0 u).norm).aestronglyMeasurable).mpr ?_
    have hb (t : ℝ) : W t ≤ √Q := by
      have h := hp.bound 0 (Nat.zero_le M) t
      rw [iteratedDeriv_zero] at h
      exact Real.sqrt_le_sqrt h
    exact weighted_integrable (E := domain ε) (isCompact_iff_compactSpace.mpr inferInstance)
      hn hb (fun t ht => by simp [W,hp.support _ ht]) hc.measurable
      (value_measurable 0 u) (fun t _ => value_le 0 u t)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall hn) (Eventually.of_forall fun t => mul_nonneg (hn t) (norm_nonneg _))
    hW hW'
  simp only [Real.rpow_two,← Real.sqrt_eq_rpow] at h
  have he (t : ℝ) : W t * (W t * ‖value 0 u t‖) = ‖profileProduct p u t‖ := by
    rw [← mul_assoc,profileProduct,norm_mul]
    simp only [W,Real.mul_self_sqrt (norm_nonneg _)]
  have hs (t : ℝ) : W t ^ 2 = ‖p t‖ := Real.sq_sqrt (norm_nonneg _)
  simp only [he,hs] at h
  exact h

def signedProfile (φ : ℝ → ℝ) (y : ℝ) : ℂ := GraphLevel.signedDensity φ y

theorem signedProfile_mass (h : Band.Bump ε φ) : (∫ y, ‖signedProfile φ y‖) ≤ 2 := by
  obtain ⟨Q,hQ⟩ := GraphKernel.signed_profileJet h 0
  have hi : Integrable (fun t => φ (-t)^2) := h.integrable.comp_neg
  have hh : (∫ y, ‖signedProfile φ y‖) ≤ ∫ y, φ y ^ 2 + φ (-y) ^ 2 := by
    refine integral_mono (profile_integrable hQ).norm (h.integrable.add hi) ?_
    intro y
    change ‖signedProfile φ y‖ ≤ φ y^2 + φ (-y)^2
    rw [signedProfile,Complex.norm_real,Real.norm_eq_abs,GraphLevel.signedDensity]
    exact abs_le.mpr ⟨by linarith only [sq_nonneg (φ y)],by linarith only [sq_nonneg (φ (-y))]⟩
  refine hh.trans_eq ?_
  rw [integral_add h.integrable hi,integral_neg_eq_self (fun t => φ t^2),h.normalized]
  norm_num

theorem signedProduct_L1 (h : Band.Bump ε φ) (u : Jet (domain ε) M) :
    (∫ t, ‖profileProduct (signedProfile φ) u t‖) ≤
      √2 * tau (signedProfile φ) (value 0 u) := by
  obtain ⟨Q,hQ⟩ := GraphKernel.signed_profileJet h M
  exact (profileProduct_L1 hQ u).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (signedProfile_mass h)) (Real.sqrt_nonneg _))

end GsqgSingular.Propagator
