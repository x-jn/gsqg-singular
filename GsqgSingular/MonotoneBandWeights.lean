/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.MonotoneBandNormalization

@[expose] public section

/-!
# Global gap and the band weight

Monotonicity transfers the variance estimates to high frequency. The
truncated weight coincides there with its value at the end of the
frequency rectangle. All comparison constants are given explicitly.
-/

noncomputable section
open Set MeasureTheory Real
open scoped InnerProductSpace
namespace GsqgSingular.Band

variable {q R ε k B : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

def omegaBand (q k B : ℝ) := B + d q * min (k ^ 2) 1
def omegaLow (q R : ℝ) := min (3/4) (oddLow q R / d q)
def omegaHigh (q R : ℝ) := max (5/4) (oddHigh q * R ^ 2 / d q)

theorem omegaLow_pos (s : Scales q R ε) : 0 < omegaLow q R :=
  lt_min (by norm_num) (div_pos (oddLow_pos s.exponent s.Rpos) (d_pos s.exponent))

theorem omegaHigh_pos (_s : Scales q R ε) : 0 < omegaHigh q R :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 5/4) (le_max_left _ _)

theorem omegaBand_nonneg (s : Scales q R ε) (k : ℝ) (hB : 0 ≤ B) :
    0 ≤ omegaBand q k B :=
  add_nonneg hB (mul_nonneg (d_pos s.exponent).le (le_min (sq_nonneg _) zero_le_one))

theorem omegaBand_pos (s : Scales q R ε) (hk : 0 < k) (hB : 0 ≤ B) :
    0 < omegaBand q k B :=
  add_pos_of_nonneg_of_pos hB (mul_pos (d_pos s.exponent)
    (lt_min (sq_pos_of_pos hk) zero_lt_one))

theorem omegaLow_le_Klo (s : Scales q R ε) (k : ℝ) (hB : 0 ≤ B) :
    omegaLow q R * omegaBand q k B ≤ Klo q R k B := by
  have h₁ : omegaLow q R ≤ 3/4 := min_le_left _ _
  have h₂ : omegaLow q R * d q ≤ oddLow q R :=
    (le_div_iff₀ (d_pos s.exponent)).mp (min_le_right _ _)
  rw [omegaBand,mul_add,← mul_assoc _ (d q)]
  exact add_le_add (mul_le_mul_of_nonneg_right h₁ hB)
    (mul_le_mul h₂ (min_le_left _ _) (le_min (sq_nonneg k) zero_le_one)
      (oddLow_pos s.exponent s.Rpos).le)

theorem Khi_le_omegaHigh (s : Scales q R ε) (hk : k ∈ Icc 0 R) (hB : 0 ≤ B) :
    Khi q k B ≤ omegaHigh q R * omegaBand q k B := by
  have h₁ : 5/4 ≤ omegaHigh q R := le_max_left _ _
  have h₂ : oddHigh q * R ^ 2 ≤ omegaHigh q R * d q :=
    (div_le_iff₀ (d_pos s.exponent)).mp (le_max_right _ _)
  have h₃ : k ^ 2 ≤ R ^ 2 * min (k ^ 2) 1 := by
    rcases le_total (k ^ 2) 1 with hl|hl
    · rw [min_eq_left hl]
      exact le_mul_of_one_le_left (sq_nonneg k) (one_le_pow₀ s.large.le)
    rw [min_eq_right hl,mul_one]
    exact pow_le_pow_left₀ hk.1 hk.2 2
  rw [omegaBand,mul_add,← mul_assoc _ (d q)]
  apply add_le_add (mul_le_mul_of_nonneg_right h₁ hB)
  refine (mul_le_mul_of_nonneg_left h₃ (oddHigh_pos s).le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₂ (le_min (sq_nonneg k) zero_le_one)

theorem D_gap_global (s : Scales q R ε) (p : Profile ε ν)
    {f : ℝ → ℝ} (hf : MemLp f 2 ν) (hk : 0 ≤ k) (hB : 0 ≤ B) :
    gap q R * variance ν f + (3/4 * B - 2 * d q) * mass ν f ≤ D ν q k B f :=
  (D_gap s p hf ⟨le_rfl,s.Rpos.le⟩ hB).trans (D_mono_frequency s p hf le_rfl hk B)

theorem K_gap_omega (s : Scales q R ε) (p : Profile ε ν)
    {f : ℝ → ℝ} (hf : MemLp f 2 ν) (hk : 0 ≤ k) (hB : 0 ≤ B) :
    gap q R * variance ν f + omegaLow q R * omegaBand q k B * mass ν f ≤ K ν q k B f := by
  have h := le_min hk s.Rpos.le
  have he : omegaBand q k B = omegaBand q (min k R) B := by
    rcases le_total k R with hr|hr
    · rw [min_eq_left hr]
    rw [min_eq_right hr,omegaBand,omegaBand,min_eq_right (one_le_pow₀ (s.large.le.trans hr)),
      min_eq_right (one_le_pow₀ s.large.le)]
  rw [he]
  refine le_trans ?_ ((K_gap s p hf ⟨h,min_le_right _ _⟩ hB).trans
    (K_mono_frequency s p hf h (min_le_left _ _) B))
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (omegaLow_le_Klo s _ hB)
    (mass_nonneg _ _))

theorem K_gap_global (s : Scales q R ε) (p : Profile ε ν)
    {f : ℝ → ℝ} (hf : MemLp f 2 ν) (hk : 0 ≤ k) (hB : 0 ≤ B) :
    gap q R * variance ν f + (3/4 * B) * mass ν f ≤ K ν q k B f := by
  have h := (K_gap s p hf ⟨le_rfl,s.Rpos.le⟩ hB).trans (K_mono_frequency s p hf le_rfl hk B)
  simpa [Klo] using h

theorem active_m_nonpos (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hB : 0 ≤ B) (hc : k ≤ kc ν q B) : m ν q k B ≤ 0 := by
  have ht := tauSq_closed s p hk hB hc
  have hm : 0 ≤ 2 * (-m ν q k B) := nonneg_of_mul_nonneg_left (ht.1.trans ht.2.2.1)
    (Khi_pos s hk hB)
  linarith

theorem tauSq_omega_bounds (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hB : 0 ≤ B) (hc : k ≤ kc ν q B) :
    -m ν q k B * (omegaLow q R * omegaBand q k B) ≤ tauSq ν q k B ∧
      tauSq ν q k B ≤ 2 * (-m ν q k B) * (omegaHigh q R * omegaBand q k B) := by
  have ht := tauSq_closed s p hk hB hc
  have hm := neg_nonneg.mpr (active_m_nonpos s p hk hB hc)
  exact ⟨(mul_le_mul_of_nonneg_left (omegaLow_le_Klo s k hB) hm).trans ht.2.1,
    ht.2.2.1.trans (mul_le_mul_of_nonneg_left
      (Khi_le_omegaHigh s ⟨hk.le,hc.trans (kc_lt s p hB).le⟩ hB) (by positivity))⟩

theorem phase_mass_bounds (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hB : 0 ≤ B) (hc : k ≤ kc ν q B) :
    omegaLow q R * omegaBand q k B ≤ ‖phaseXi s p (k,B)‖ ^ 2 ∧
    ‖phaseXi s p (k,B)‖ ^ 2 ≤ 2 * (omegaHigh q R * omegaBand q k B) ∧
    1 ≤ 2 * (omegaHigh q R * omegaBand q k B) * ‖phaseEta s p (k,B)‖ ^ 2 ∧
    omegaLow q R * omegaBand q k B * ‖phaseEta s p (k,B)‖ ^ 2 ≤ 1 := by
  have hr := hc.trans (kc_lt s p hB).le
  have hn := phase_normalized s p (z := (k,B)) ⟨hk,hB,hc⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hn.bounds s p hk hr hB
  have hl := omegaLow_le_Klo s k hB
  have hu := mul_le_mul_of_nonneg_left (Khi_le_omegaHigh s ⟨hk.le,hr⟩ hB) zero_le_two
  exact ⟨hl.trans h₁,h₂.trans hu,h₃.trans (mul_le_mul_of_nonneg_right hu (sq_nonneg _)),
    (mul_le_mul_of_nonneg_right hl (sq_nonneg _)).trans h₄⟩

theorem phase_response_bounds (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hB : 0 ≤ B) (hc : k ≤ kc ν q B) :
    (-m ν q k B) / (2 * ratioK q R) ≤ tauSq ν q k B * ‖phaseEta s p (k,B)‖ ^ 2 ∧
    tauSq ν q k B * ‖phaseEta s p (k,B)‖ ^ 2 ≤ 2 * ratioK q R * (-m ν q k B) := by
  have hr := hc.trans (kc_lt s p hB).le
  have hn := phase_normalized s p (z := (k,B)) ⟨hk,hB,hc⟩
  obtain ⟨_,_,h₃,h₄⟩ := hn.bounds s p hk hr hB
  have ht := tauSq_closed s p hk hB hc
  have hm := neg_nonneg.mpr (active_m_nonpos s p hk hB hc)
  have hp := ratioK_pos s
  have hv := sq_nonneg ‖phaseEta s p (k,B)‖
  have hu := mul_le_mul_of_nonneg_right (Khi_le s k hB) hv
  constructor
  · rw [div_le_iff₀ (by positivity : 0 < 2 * ratioK q R)]
    have hl : 1 ≤ 2 * ratioK q R * Klo q R k B * ‖phaseEta s p (k,B)‖ ^ 2 := by
      dsimp only at h₃
      linarith only [hu,h₃]
    linarith only [mul_le_mul_of_nonneg_left hl hm,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht.2.1 hv) hp.le]
  dsimp only at h₄
  have hl : Khi q k B * ‖phaseEta s p (k,B)‖ ^ 2 ≤ ratioK q R := by
    linarith only [hu,mul_le_mul_of_nonneg_left h₄ hp.le]
  linarith only [mul_le_mul_of_nonneg_left hl hm,mul_le_mul_of_nonneg_right ht.2.2.1 hv]

end GsqgSingular.Band
