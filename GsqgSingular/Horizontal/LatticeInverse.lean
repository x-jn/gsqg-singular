/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.LatticeSynthesis
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-!
# Inversion with the horizontal normalization 1/(2πN)

The entire jet path, including the zero mode, is recovered from the
synthesized graph by integration over one lattice period. No coefficient
representatives are chosen in this identity.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 680000
open Set MeasureTheory
open scoped ENNReal Real
namespace GsqgSingular.Horizontal.Capped
open VerticalJet

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {G : Grid} {K : ℝ≥0∞} {W : Weights T} {E : Set ℝ} [CompactSpace E] {m : ℕ}

def Grid.period (G : Grid) : ℝ := 2 * π * G.N

theorem Grid.period_pos (G : Grid) : 0 < G.period := by
  have := G.positive
  unfold period
  positivity

def Grid.cell (G : Grid) := Icc (-(G.period/2)) (G.period/2)

theorem Grid.volume (G : Grid) : volume.real G.cell = G.period := by
  have hp := G.period_pos
  rw [cell, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
  ring

theorem phase_period (G : Grid) (j : ℤ) (x : ℝ) :
    phase G j (x+G.period) = phase G j x := by
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨j, ?_⟩
  have hn : (G.N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr G.positive.ne'
  unfold Grid.freq Grid.period
  push_cast
  field_simp

theorem phase_product (G : Grid) (j l : ℤ) (x : ℝ) :
    phase G (-j) x * phase G l x = phase G (l-j) x := by
  rw [sub_eq_add_neg, phase, phase, phase, Grid.freq_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem integral_phase_ne_zero (G : Grid) {j : ℤ} (hj : j ≠ 0) :
    (∫ x in G.cell, phase G j x) = 0 := by
  have hk : G.freq j ≠ 0 := by
    intro h
    exact hj (G.freq_injective (h.trans G.freq_zero.symm))
  have hc : (↑(G.freq j) : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hk) Complex.I_ne_zero
  have he (x : ℝ) : phase G j x = Complex.exp (↑(G.freq j) * Complex.I * (x : ℂ)) := by
    rw [phase, Complex.ofReal_mul, mul_right_comm]
  have hp := phase_period G j (-(G.period/2))
  rw [show -(G.period/2) + G.period = G.period/2 by ring, he, he] at hp
  simp_rw [he]
  rw [Grid.cell, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_self (half_pos G.period_pos).le),
    integral_exp_mul_complex hc, hp, sub_self, zero_div]

theorem integral_phase_zero (G : Grid) : (∫ x in G.cell, phase G 0 x) = ↑G.period := by
  simp [phase, G.volume]

theorem periodic (u : Space G K W E m) (t : T) (x : ℝ) :
    synth G K W E m (x+G.period) t u = synth G K W E m x t u := by
  rw [← (synth_hasSum _ _ _).tsum_eq, ← (synth_hasSum _ x _).tsum_eq]
  exact tsum_congr fun j => by rw [wave, wave, phase_period]

theorem integral_wave (u : Space G K W E m) (t : T) (j : ℤ) :
    (∫ x in G.cell, phase G (-j) x • synth G K W E m x t u) =
      (G.period : ℂ) • coeff u j t := by
  let f := fun l x => phase G (l-j) x • coeff u l t
  have hs (x : ℝ) : (∑' l, f l x) = phase G (-j) x • synth G K W E m x t u := by
    rw [← (synth_hasSum _ _ _).tsum_eq, ← (wave_absolute u x t).of_norm.tsum_const_smul (phase G (-j) x)]
    exact tsum_congr fun l => by simp only [f, wave, smul_smul, phase_product]
  have hi (l : ℤ) : IntegrableOn (f l) G.cell := by
    have hc : Continuous (f l) := by unfold f phase; fun_prop
    exact hc.continuousOn.integrableOn_compact isCompact_Icc
  have hj : Summable (fun l => ∫ x in G.cell, ‖f l x‖) := by
    have h := ((hasSum_weight u).summable.mul_left (W.w t)).mul_left G.period
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_ h
    intro l
    simp only [f, norm_smul, phase_norm, one_mul, setIntegral_const, G.volume, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (norm_coeff u l t) G.period_pos.le
  simp_rw [← hs]
  rw [← integral_tsum_of_summable_integral_norm hi hj, tsum_eq_single j]
  · rw [show f j = fun x => phase G 0 x • coeff u j t by simp [f],
      integral_smul_const, integral_phase_zero]
  · intro i hi
    unfold f
    rw [integral_smul_const, integral_phase_ne_zero G (sub_ne_zero.mpr hi), zero_smul]

/-- The genuine Fourier coefficient of the synthesized path, with values
in the vertical jet space. -/
theorem inversion (u : Space G K W E m) (t : T) (j : ℤ) :
    coeff u j t = (G.period : ℂ)⁻¹ •
      ∫ x in G.cell, phase G (-j) x • synth G K W E m x t u := by
  rw [integral_wave, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr G.period_pos.ne')]

theorem ext_synth {u v : Space G K W E m}
    (h : ∀ x t, synth G K W E m x t u = synth G K W E m x t v) : u = v := by
  refine Capped.ext fun j => ContinuousMap.ext fun t => ?_
  rw [inversion u, inversion v]
  simp only [h]

end GsqgSingular.Horizontal.Capped
