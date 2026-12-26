module

public import GsqgSingular.HyperplaneSpectrum
public import GsqgSingular.BandSigma

@[expose] public section

/-!
# A single lower bound on the symplectic angle

The ratio between the lower and upper estimates for K controls the
pairing down to zero frequency. This gives the square-root bound in the
distance to the upper edge over the full unstable interval.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open MeasureTheory Set
open scoped RealInnerProductSpace
open Band (Space Scales Profile Mode)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
variable {q R ε k a A C D z : ℝ} {x y : Space ν}

/-- Writing the eigenvalue as `k * a` agrees with the intrinsic growth
rate defined through the variational pencil. -/
theorem mode_sigma (s : Scales q R ε) (p : Profile ε ν) (hk : 0 < k) (ha : 0 < a)
    (hx : ⟪Band.e ν,x⟫ = 1) (hm : Mode ν q k 0 a x y) : Band.sigma ν q k 0 = k * a := by
  rw [Band.sigma, ← (hm.level s p ha hx).eq_tauSq s p hk le_rfl, Real.sqrt_sq ha.le]

theorem mode_angle_sq (s : Scales q R ε) (p : Profile ε ν) (hk : 0 < k) (ha : 0 < a)
    (hx : ⟪Band.e ν,x⟫ = 1) (hm : Mode ν q k 0 a x y) :
    Band.derivativeLow q R * Band.oddLow q R * (Band.kc ν q 0 - k) ≤
      (Band.oddHigh q * R) ^ 2 * ⟪x,y⟫ ^ 2 := by
  have hx' : x ≠ 0 := by intro hz; simp [hz] at hx
  have hcut := Band.mode_in_band s p hk le_rfl ha hx' hm
  have hR := Band.kc_lt s p (le_refl 0)
  have hkR := hcut.le.trans hR.le
  have hB : (0:ℝ) ∈ Icc 0 (Band.Bstar ν q) := ⟨le_rfl, (Band.Bstar_pos s p).le⟩
  have hder : Band.derivativeLow q R * (Band.kc ν q 0 - k) ≤ -Band.m ν q k 0 := by
    have h := (Band.m_frequency s p (Band.shear_range s p hB) hk.le hcut.le hR.le).1
    rw [Band.kc_root s p hB, zero_sub] at h
    rw [Band.derivativeLow,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (Band.frequency_power s hk le_rfl hcut.le hR.le).1
      (Band.slope_pos s.exponent R).le).trans h
  have h₁ := (Band.tauSq_band s p hk le_rfl hcut).2.1
  rw [← (hm.level s p ha hx).eq_tauSq s p hk le_rfl, Band.Klo, mul_zero, zero_add] at h₁
  have h₂ := (hm.bounds s p hk le_rfl ha hx).2.1
  rw [Band.Khi, mul_zero, zero_add] at h₂
  have h₃ := pow_le_pow_left₀ ha.le h₂ 2
  have hlo := Band.oddLow_pos s.exponent s.Rpos
  have hhi := Band.oddHigh_pos s
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hk)
  calc
    _ = (Band.derivativeLow q R * (Band.kc ν q 0 - k)) * (Band.oddLow q R * k ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hder (by positivity)
    _ ≤ a ^ 2 := h₁
    _ ≤ _ := h₃
    _ = (Band.oddHigh q * k) ^ 2 * ⟪x,y⟫ ^ 2 * k ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hkR hhi.le) 2)
      (sq_nonneg _)) (sq_nonneg _)

theorem mode_angle_uniform (s : Scales q R ε) (p : Profile ε ν) :
    ∃ c > 0, c ≤ 1 ∧ ∀ {k a : ℝ} {x y : Space ν},
      0 < k → 0 < a → ⟪Band.e ν,x⟫ = 1 → Mode ν q k 0 a x y →
      c * Real.sqrt (Band.kc ν q 0 - k) ≤ |⟪x,y⟫| := by
  let m := Band.derivativeLow q R * Band.oddLow q R
  let M := Band.oddHigh q * R
  have hm : 0 < m := mul_pos (Band.derivativeLow_pos s) (Band.oddLow_pos s.exponent s.Rpos)
  have hM : 0 < M := mul_pos (Band.oddHigh_pos s) s.Rpos
  refine ⟨min 1 (Real.sqrt m / M), lt_min zero_lt_one (by positivity), min_le_left _ _,?_⟩
  intro k a x y hk ha hx hmode
  have h := Real.sqrt_le_sqrt (mode_angle_sq s p hk ha hx hmode)
  rw [Real.sqrt_mul hm.le, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hM.le,
    Real.sqrt_sq_eq_abs] at h
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hM, mul_comm _ M]
  exact h

omit [IsProbabilityMeasure ν] in
/-- Replace the speed denominator by any smaller positive scale
controlled by the symplectic angle. -/
theorem retune (hd : LineData k a A x y)
    {H : Pair (Space ν) →L[ℝ] Pair (Space ν)} {σ : ℝ}
    (hu : Unstable (pairRotation _) k H σ (growing x y) (modeTerminal x y) C D)
    (hz : 0 < z) (hz' : z ≤ 1) (hangle : z ≤ |⟪x,y⟫|) :
    Unstable (pairRotation _) k H σ (growing x y) (modeTerminal x y) C
      (projectionCost A z) := by
  have hd' : LineData k z A x y :=
    ⟨hd.freq,hz,hd.coeff,hd.freq_le,hz'.trans hd.coeff,hd.angle,hd.norm_x,hd.norm_y,hd.long,
      hangle.trans (le_mul_of_one_le_left hd.angle.le hd.coeff)⟩
  exact ⟨hu.toEigenpair,hu.freq,hu.rate,hu.base,hd'.cost_nonneg,hd'.plus,hd'.minus,
    hu.sum,hu.speed,hu.central⟩

end GsqgSingular.Hyperplane
