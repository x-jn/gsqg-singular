/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothScaled

@[expose] public section

/-! # Compact parameter bounds for the balanced pair -/

noncomputable section
open Set MeasureTheory Filter Real
open scoped InnerProductSpace ContDiff
namespace GsqgSingular.Band
open Smooth

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {q R ε k B : ℝ}

def ratioCap (q R : ℝ) := 4 * d q * omegaHigh q R

def parameterSet (q R : ℝ) : Set Parameters :=
  (Icc 0 (4*d q) ×ˢ Icc 0 (√(ratioCap q R * (5*d q)))) ×ˢ
  (Icc 0 (5*d q) ×ˢ Icc 0 (ratioCap q R))

theorem parameterSet_compact (q R : ℝ) : IsCompact (parameterSet q R) :=
  (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)

theorem parameterSet_mem (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hB : 0 ≤ B) (hc : k ≤ kc ν q B) :
    parameters B (omegaBand q k B) (tauSq ν q k B) ∈ parameterSet q R := by
  have hd := d_pos s.exponent
  have hu := omegaHigh_pos s
  have he := shear_active s p hk hB hc
  have hw := omegaBand_pos s hk hB
  have hw' : omegaBand q k B ≤ 5 * d q := by
    rw [omegaBand]
    linarith only [he.2,mul_le_mul_of_nonneg_left (min_le_right (k^2) 1) hd.le]
  have ht := (phase_normalized s p (z := (k,B)) ⟨hk,hB,hc⟩).nonneg
  have hr : 0 ≤ ratioCap q R := mul_nonneg (by positivity) hu.le
  have ht' : tauSq ν q k B ≤ ratioCap q R * omegaBand q k B := by
    refine (tauSq_omega_bounds s p hk hB hc).2.trans ?_
    rw [ratioCap,mul_assoc (4*d q)]
    exact mul_le_mul_of_nonneg_right (by linarith [m_lower s p hk.le hB]) (by positivity)
  exact ⟨⟨he,⟨sqrt_nonneg _,sqrt_le_sqrt
    (ht'.trans (mul_le_mul_of_nonneg_left hw' hr))⟩⟩,
    ⟨⟨hw.le,hw'⟩,⟨div_nonneg ht hw.le,(div_le_iff₀ hw).mpr ht'⟩⟩⟩

def balancedMass (q R : ℝ) := 2 * (1 + 2 * omegaHigh q R + (omegaLow q R)⁻¹)

def balanced (s : Scales q R ε) (p : Profile ε ν) (k B : ℝ) :=
  parity ((√(omegaBand q k B))⁻¹ • phaseXi s p (k,B))
    (√(omegaBand q k B) • phaseEta s p (k,B))

theorem balanced_mass (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hB : 0 ≤ B) (hc : k ≤ kc ν q B) :
    (∫ z, ‖balanced s p k B z‖ ∂both ν) ≤ balancedMass q R := by
  have hw := omegaBand_pos s hk hB
  have hw' := sqrt_pos.mpr hw
  have hl := omegaLow_pos s
  obtain ⟨_,hu,_,hv⟩ := phase_mass_bounds s p hk hB hc
  have h₁ : ‖(√(omegaBand q k B))⁻¹ • phaseXi s p (k,B)‖^2 ≤ 2 * omegaHigh q R := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hw').le,mul_pow,inv_pow,sq_sqrt hw.le,
      inv_mul_le_iff₀ hw]
    exact hu.trans (le_of_eq (by ring))
  have h₂ : ‖√(omegaBand q k B) • phaseEta s p (k,B)‖^2 ≤ (omegaLow q R)⁻¹ := by
    rw [norm_smul,Real.norm_of_nonneg hw'.le,mul_pow,sq_sqrt hw.le,← one_div,le_div_iff₀ hl]
    exact (le_of_eq (by ring)).trans hv
  unfold balanced balancedMass
  exact (parity_mass s p _ _).trans
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl h₁) h₂) zero_le_two)

theorem balanced_fixed {φ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]
    (s : Scales q R ε) (h : Bump ε φ)
    (hk : 0 < k) (hB : 0 ≤ B) (hc : k ≤ kc (density φ) q B) :
    balanced s h.profile k B =ᵐ[both (density φ)]
      coupled (Smooth.direct s φ) (Smooth.reverse s φ)
        (parameters B (omegaBand q k B) (tauSq (density φ) q k B))
        q k (scalarWave φ (balanced s h.profile k B)) := by
  have hn := phase_normalized s h.profile (z := (k,B)) ⟨hk,hB,hc⟩
  have hw := omegaBand_pos s hk hB
  exact (hn.rescale s h.profile hw).fixed s h hk hB hn.nonneg hw

end GsqgSingular.Band
