/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphCutoff
public import GsqgSingular.LateGraphDecay

@[expose] public section

/-!
# Sampling the genuine normalized Fourier coefficients

The coefficient uses Haar probability measure on the circle. Its
integral on the real lift carries the factor 1/(2π B_x). The scaled
real-line formula includes the zero frequency.
-/

noncomputable section
open Set MeasureTheory Real
open scoped ComplexConjugate
namespace GsqgSingular.LateGraph
open Horizontal.Capped (Grid phase)
open PacketBudget (plateau plateau_sample)

def etaComplex (G : Grid) (Δ : ℝ) (i : ℕ) : C(AddCircle G.period, ℂ) :=
  ⟨fun z => (etaCircle G Δ i z : ℂ), Complex.continuous_ofReal.comp (etaCircle G Δ i).continuous⟩

def etaCoeff (G : Grid) (Δ : ℝ) (i : ℕ) := AddCircle.fourierCoeff (etaComplex G Δ i)

theorem grid_phase (G : Grid) (j : ℤ) (x : ℝ) :
    AddCircle.fourier j (x : AddCircle G.period) = phase G j x := by
  rw [AddCircle.fourier_coe_apply, phase]
  congr 1
  apply (div_eq_iff (Complex.ofReal_ne_zero.mpr G.period_pos.ne')).mpr
  have hn : (G.N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr G.positive.ne'
  unfold Grid.freq Grid.period
  push_cast
  field_simp

theorem etaCoeff_integral (G : Grid) (Δ : ℝ) (i : ℕ) (j : ℤ) :
    etaCoeff G Δ i j = (1/G.period) •
      ∫ x in G.cell, phase G (-j) x * (eta G Δ i x:ℂ) := by
  rw [etaCoeff, AddCircle.fourierCoeff_eq_intervalIntegral _ j (-(G.period/2)),
    show -(G.period/2)+G.period = G.period/2 by ring,
    intervalIntegral.integral_of_le (neg_le_self (half_pos G.period_pos).le),
    ← integral_Icc_eq_integral_Ioc]
  simp only [grid_phase, smul_eq_mul]
  rfl

theorem etaCoeff_synthesis {G : Grid} {Δ : ℝ} {i : ℕ}
    (h : Summable (etaCoeff G Δ i)) (x : ℝ) :
    HasSum (fun j => etaCoeff G Δ i j * phase G j x) (eta G Δ i x : ℂ) := by
  have hs := AddCircle.hasSum_fourier_series_apply_of_summable (f := etaComplex G Δ i)
    h (x : AddCircle G.period)
  simp only [grid_phase, smul_eq_mul] at hs
  exact hs

theorem etaCoeff_conj (G : Grid) (Δ : ℝ) (i : ℕ) (j : ℤ) :
    conj (etaCoeff G Δ i j) = etaCoeff G Δ i (-j) := by
  rw [etaCoeff_integral, etaCoeff_integral, Complex.real_smul, Complex.real_smul,
    map_mul, Complex.conj_ofReal, ← integral_conj]
  simp only [map_mul, phase, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I,
    Grid.freq_neg, map_neg, neg_neg, neg_mul, Complex.ofReal_neg, mul_neg]

theorem etaCoeff_even (G : Grid) (Δ : ℝ) (i : ℕ) (j : ℤ) :
    etaCoeff G Δ i (-j) = etaCoeff G Δ i j := by
  rw [etaCoeff_integral, etaCoeff_integral, neg_neg]
  have he := intervalIntegral.integral_comp_neg
    (a := -(G.period/2)) (b := G.period/2)
    (fun x => phase G j x * (eta G Δ i x : ℂ))
  rw [neg_neg, intervalIntegral.integral_of_le (neg_le_self (half_pos G.period_pos).le),
    intervalIntegral.integral_of_le (neg_le_self (half_pos G.period_pos).le),
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc] at he
  rw [Grid.cell, ← he]
  simp only [phase, mul_neg, eta_even _ _ _ _, Grid.freq_neg, neg_mul]

theorem etaCoeff_real (G : Grid) (Δ : ℝ) (i : ℕ) (j : ℤ) :
    conj (etaCoeff G Δ i j) = etaCoeff G Δ i j := by
  rw [etaCoeff_conj, etaCoeff_even]

variable {G : Grid} {Δ : ℝ} {i : ℕ}

/-- The whole support fits in the central cell. -/
def Fits (G : Grid) (Δ : ℝ) (i : ℕ) : Prop :=
  ((i:ℝ)+2+1/8)*Δ ≤ G.period/2

theorem fits_of_step (hΔ : 0 < Δ) (h : Δ/G.N ≤ ((i:ℝ)+2)⁻¹) :
    Fits G Δ i := by
  have hn : 0 < (G.N:ℝ) := by exact_mod_cast G.positive
  rw [← one_div, div_le_div_iff₀ hn (by positivity), one_mul] at h
  have hp := mul_le_mul_of_nonneg_right Real.two_le_pi hn.le
  unfold Fits Grid.period
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hΔ.le]

theorem etaCoeff_sample (hΔ : 0 < Δ) (hG : Fits G Δ i) (j : ℤ) :
    etaCoeff G Δ i j = (Δ/G.period) •
      transform (window ((i:ℝ)+2)) (G.freq (-j) * Δ) := by
  have he : (∫ x in G.cell, phase G (-j) x * (eta G Δ i x:ℂ)) =
      ∫ x, phase G (-j) x * (central Δ i x:ℂ) := by
    have hz : ∀ x, x ∉ G.cell → phase G (-j) x * (central Δ i x:ℂ) = 0 := by
      intro x hx
      have ht : G.period/2 < |x| := lt_of_not_ge fun hh => hx (abs_le.mp hh)
      rw [central_zero hΔ (le_trans hG ht.le), Complex.ofReal_zero, mul_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    dsimp only
    rw [eta_eq Δ i (G := G) (abs_le.mpr hx)]
  have hs : (∫ x, phase G (-j) x * (central Δ i x:ℂ)) =
      Δ • transform (window ((i:ℝ)+2)) (G.freq (-j) * Δ) := by
    have hd := Measure.integral_comp_div (fun t =>
      wave (G.freq (-j)*Δ) t * (window ((i:ℝ)+2) t : ℂ)) Δ
    rw [abs_of_pos hΔ] at hd
    simp only [wave, mul_assoc (G.freq (-j)) Δ, mul_div_cancel₀ _ hΔ.ne'] at hd
    simpa only [phase, central, transform, wave, mul_assoc (G.freq (-j)) Δ] using hd
  rw [etaCoeff_integral, he, hs, smul_smul, one_div, inv_mul_eq_div]

theorem freq_natAbs (G : Grid) (j : ℤ) : |G.freq j| = j.natAbs / (G.N:ℝ) := by
  rw [Grid.freq, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) G.N), Nat.cast_natAbs, Int.cast_abs]

theorem etaCoeff_decay :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ (G : Grid) {Δ : ℝ}, 0 < Δ →
      ∀ i : ℕ, Fits G Δ i → ∀ j : ℤ,
      ‖etaCoeff G Δ i j‖ ≤ A * (Δ/G.N * plateau ((i:ℝ)+2) (j.natAbs * (Δ/G.N))) *
        exp (-c * √(j.natAbs * (Δ/G.N))) := by
  obtain ⟨A,c,hA,hc,h⟩ := window_transform_decay
  refine ⟨A/(2*π),c,by positivity,hc,fun G Δ hΔ i hG j => ?_⟩
  have hN : 0 < (G.N:ℝ) := by exact_mod_cast G.positive
  have hl : 1 ≤ (i:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have hs := h _ hl (G.freq (-j)*Δ)
  rw [abs_mul, abs_of_pos hΔ, Grid.freq_neg, abs_neg, freq_natAbs,
    div_mul_eq_mul_div, mul_div_assoc] at hs
  rw [etaCoeff_sample hΔ hG, Grid.freq_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hΔ G.period_pos)]
  apply (mul_le_mul_of_nonneg_left hs (div_pos hΔ G.period_pos).le).trans_eq
  unfold Grid.period
  ring

theorem etaCoeff_branches :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ (G : Grid) {Δ : ℝ}, 0 < Δ →
      ∀ i : ℕ, Fits G Δ i → ∀ j : ℤ,
      ‖etaCoeff G Δ i j‖ ≤ A * (G.N:ℝ)⁻¹ *
        (if j = 0 then ((i:ℝ)+2)*Δ else min (((i:ℝ)+2)*Δ) |G.freq j|⁻¹) *
        exp (-c * √(Δ*|G.freq j|)) := by
  obtain ⟨A,c,hA,hc,h⟩ := etaCoeff_decay
  refine ⟨A,c,hA,hc,fun G Δ hΔ i hG j => ?_⟩
  have hN : 0 < (G.N:ℝ) := by exact_mod_cast G.positive
  apply (h G hΔ i hG j).trans_eq
  rw [plateau_sample j.natAbs hN hΔ, freq_natAbs,
    show (j.natAbs : ℝ) * (Δ/G.N) = Δ * (j.natAbs/G.N) by ring]
  simp only [Int.natAbs_eq_zero]
  split <;> ring

end GsqgSingular.LateGraph
