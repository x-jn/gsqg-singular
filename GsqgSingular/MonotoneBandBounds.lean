/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.MonotoneBandHellmann
public import GsqgSingular.MonotoneBandQuadratic
public import GsqgSingular.MonotoneBandWeights

@[expose] public section

/-!
# Two-sided derivative bounds for the squared phase rate

The shear derivative has competing terms of orders M and ω, where
M is the negative of the bottom eigenvalue. For the frequency derivative
the two orders are kM and k^(q-1)ω. The variance term from the odd block
is absorbed in the latter, using k ≤ R^(2-q) k^(q-1).
-/

noncomputable section
open Set MeasureTheory Real
open scoped InnerProductSpace
namespace GsqgSingular.Band

variable {q R ε k B : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem phaseShear_bounds (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hB : 0 ≤ B) (hc : k ≤ kc ν q B) :
    3/4 * ((-m ν q k B) / (2 * ratioK q R)) - 5/2 * (omegaHigh q R * omegaBand q k B)
      ≤ phaseShear s p k B ∧
    phaseShear s p k B ≤
      5/4 * (2 * ratioK q R * (-m ν q k B)) - 3/4 * (omegaLow q R * omegaBand q k B) := by
  have hx := phase_mass_bounds s p hk hB hc
  have hy := phase_response_bounds s p hk hB hc
  have ht := (tauSq_closed s p hk hB hc).1
  have hD := Y_bounds s p (Lp.memLp (phaseXi s p (k,B)))
  have hK := Y_bounds s p (Lp.memLp (phaseEta s p (k,B)))
  rw [mass_space] at hD hK
  unfold phaseShear
  exact ⟨by linarith only [hy.1,hx.2.1,mul_le_mul_of_nonneg_left hK.1 ht,hD.2],
    by linarith only [hy.2,hx.1,mul_le_mul_of_nonneg_left hK.2 ht,hD.1]⟩

def oddCost (q R : ℝ) := 8 * oddHigh q * d q / gap q R * R ^ (2-q)

theorem oddCost_pos (s : Scales q R ε) : 0 < oddCost q R := by
  have := oddHigh_pos s
  have := d_pos s.exponent
  have := s.gap_pos
  have := s.Rpos
  unfold oddCost
  positivity

theorem frequency_power_cost (s : Scales q R ε) (hk : 0 < k) (hr : k ≤ R) :
    k ≤ R ^ (2-q) * k ^ (q-1) := by
  have h := mul_le_mul_of_nonneg_right
    (rpow_le_rpow hk.le hr (show 0 ≤ 2-q by linarith [s.exponent.2]))
    (rpow_nonneg hk.le (q-1))
  rwa [← rpow_add hk,show 2-q+(q-1) = 1 by ring,rpow_one] at h

theorem phase_odd_cost (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hB : 0 ≤ B) (hc : k ≤ kc ν q B) :
    tauSq ν q k B * (oddHigh q * (2*k) / gap q R) ≤
      oddCost q R * k ^ (q-1) * (omegaHigh q R * omegaBand q k B) := by
  have hr := hc.trans (kc_lt s p hB).le
  have hd := d_pos s.exponent
  have hh := oddHigh_pos s
  have hg := s.gap_pos
  have hw := omegaBand_pos s hk hB
  have hH := omegaHigh_pos s
  have ht := (tauSq_upper s p hk hB hc).trans (mul_le_mul_of_nonneg_left
    (Khi_le_omegaHigh s ⟨hk.le,hr⟩ hB) (by positivity))
  refine (mul_le_mul_of_nonneg_right ht (by positivity :
    0 ≤ oddHigh q * (2*k) / gap q R)).trans ?_
  have he := mul_le_mul_of_nonneg_left (frequency_power_cost s hk hr)
    (by positivity : 0 ≤ 8 * oddHigh q * d q / gap q R * (omegaHigh q R * omegaBand q k B))
  unfold oddCost
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

def evenCost (q R : ℝ) := 4 * L q 1 0 * q + oddCost q R

theorem evenCost_pos (s : Scales q R ε) : 0 < evenCost q R :=
  add_pos (mul_pos (mul_pos (by norm_num) (L_pos s.exponent zero_lt_one 0)) s.exponent.1)
    (oddCost_pos s)

theorem phaseFrequency_bounds (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hB : 0 ≤ B) (hc : k ≤ kc ν q B) :
    oddLow q R * (2*k) * ((-m ν q k B) / (2 * ratioK q R)) -
        evenCost q R * k ^ (q-1) * (omegaHigh q R * omegaBand q k B)
      ≤ phaseFrequency s p k B ∧
    phaseFrequency s p k B ≤
      oddHigh q * (2*k) * (2 * ratioK q R * (-m ν q k B)) -
        slope q R * (q * k ^ (q-1)) * (omegaLow q R * omegaBand q k B) := by
  have ht := (tauSq_closed s p hk hB hc).1
  have h := phase_normalized s p (z := (k,B)) ⟨hk,hB,hc⟩
  have hr := hc.trans (kc_lt s p hB).le
  have hK := h.deriv_K s p hk hr hB
  have hD := h.deriv_D s p hk hr hB
  have hx := phase_mass_bounds s p hk hB hc
  have hy := phase_response_bounds s p hk hB hc
  have := s.exponent.1
  have := L_pos s.exponent zero_lt_one 0
  have := slope_pos s.exponent R
  have := oddHigh_pos s
  have := oddLow_pos s.exponent s.Rpos
  dsimp only [phaseFrequency,phaseDerivative,evenCost] at ⊢
  dsimp only at hK hD
  constructor
  · have h₁ := mul_le_mul_of_nonneg_left hy.1 (by positivity : 0 ≤ oddLow q R * (2*k))
    have h₂ := mul_le_mul_of_nonneg_left hx.2.1
      (by positivity : 0 ≤ 2 * L q 1 0 * (q * k ^ (q-1)))
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hK.1 ht,hD.2,phase_odd_cost s p hk hB hc]
  have h₁ := mul_le_mul_of_nonneg_left hy.2 (by positivity : 0 ≤ oddHigh q * (2*k))
  have h₂ := mul_le_mul_of_nonneg_left hx.1
    (by positivity : 0 ≤ slope q R * (q * k ^ (q-1)))
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hK.2 ht,hD.1]

theorem tauSq_deriv_B_bounds (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hB : 0 < B) (hc : k < kc ν q B) :
    deriv (fun b => tauSq ν q k b) B ∈ Icc
      (3/4 * ((-m ν q k B) / (2 * ratioK q R)) - 5/2 * (omegaHigh q R * omegaBand q k B))
      (5/4 * (2 * ratioK q R * (-m ν q k B)) - 3/4 * (omegaLow q R * omegaBand q k B)) := by
  rw [(tauSq_shear_hasDerivAt s p hk hB hc).deriv]
  exact phaseShear_bounds s p hk hB.le hc.le

theorem tauSq_deriv_k_bounds (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hB : 0 ≤ B) (hc : k < kc ν q B) :
    deriv (fun h => tauSq ν q h B) k ∈ Icc
      (oddLow q R * (2*k) * ((-m ν q k B) / (2 * ratioK q R)) -
        evenCost q R * k ^ (q-1) * (omegaHigh q R * omegaBand q k B))
      (oddHigh q * (2*k) * (2 * ratioK q R * (-m ν q k B)) -
        slope q R * (q * k ^ (q-1)) * (omegaLow q R * omegaBand q k B)) := by
  rw [(tauSq_frequency_hasDerivAt s p hk hB hc).deriv]
  exact phaseFrequency_bounds s p hk hB hc.le

end GsqgSingular.Band
