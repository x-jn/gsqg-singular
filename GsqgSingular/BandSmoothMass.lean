/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandScalar
public import GsqgSingular.BandHigh
public import GsqgSingular.BandRigidity

@[expose] public section

/-! # Uniform scalar mass of spectral modes -/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace
namespace GsqgSingular.Band
variable {ν : Measure ℝ} {ε q R k B a : ℝ} {φ : ℝ → ℝ}

theorem Bump.scalarWave_mass (h : Bump ε φ) (hε : ε ≤ 1/10)
    {f : ℝ → ℂ} (hf : MemLp f 2 (both (density φ))) :
    (∫ z, ‖scalarWave φ f z‖) ≤ ∫ z, ‖f z‖ ∂both (density φ) := by
  have hp := h.probability
  have hfin : IsFiniteMeasure (both (density φ)) := by unfold both; infer_instance
  have hi := (h.graph_integrable hε).mp (hf.integrable (by norm_num)).norm
  rw [h.graph_integral hε]
  refine integral_mono (h.scalarWave_integrable hε hf).norm hi (fun z => ?_)
  rw [h.scalarWave_eq hε,norm_mul,norm_smul,Real.norm_of_nonneg (sq_nonneg _),smul_eq_mul]
  have ht : ‖(Real.sign z:ℂ)‖ ≤ 1 := by
    rcases Real.sign_apply_eq z with h | h | h <;> simp [h]
  exact mul_le_of_le_one_left (by positivity) ht

theorem parity_mass [IsProbabilityMeasure ν] (s : Scales q R ε) (p : Profile ε ν)
    (x y : Space ν) :
    (∫ z, ‖parity x y z‖ ∂both ν) ≤ 2 * (1 + ‖x‖^2 + ‖y‖^2) := by
  have hfin : IsFiniteMeasure (both ν) := by unfold both; infer_instance
  have hi := ((parity_memLp s p x y).integrable (by norm_num)).norm
  obtain ⟨h₁,h₂⟩ := integrable_add_measure.mp hi
  have hr : (∫ z, ‖parity x y z‖ ∂both ν) = 2 * ∫ z, ‖parity x y z‖ ∂ν := by
    rw [both,integral_add_measure h₁ h₂,integral_map_equiv,two_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change ‖parity x y (-z)‖ = ‖parity x y z‖
    rw [parity_neg,norm_neg,Complex.norm_conj]
  rw [hr]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hx := (Lp.memLp x).integrable_sq
  have hy := (Lp.memLp y).integrable_sq
  have hz := integrable_const (μ := ν) (1:ℝ)
  have hb : ∀ᵐ z ∂ν, ‖parity x y z‖ ≤ 1 + x z ^ 2 + y z ^ 2 := by
    filter_upwards [p.strip] with z hz'
    rw [parity_pos x y (by linarith [(s.point hz').1])]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs]
    nlinarith [sq_nonneg (|x z|-1/2),sq_nonneg (|y z|-1/2),sq_abs (x z),sq_abs (y z)]
  have he := integral_mono_ae h₁ ((hz.add hx).add hy) hb
  rw [integral_add' (hz.add hx) hy,integral_add' hz hx,integral_const,probReal_univ,one_smul] at he
  rw [← mass_space,← mass_space]
  exact he

def highMass (q R : ℝ) := 2 * (3 + 4 * d q / floorK q R (3/4*cutoffFloor q))

theorem Mode.high_mass [IsProbabilityMeasure (density φ)]
    {x y : Space (density φ)} (hm : Mode (density φ) q k 0 a x y) (s : Scales q R ε)
    (h : Bump ε φ) (hk : 3/4 * kc (density φ) q 0 ≤ k)
    (ha : 0 < a) (hx : ⟪e (density φ),x⟫_ℝ = 1) :
    (∫ z, ‖scalarWave φ (parity x y) z‖) ≤ highMass q R := by
  let δ := 3/4 * cutoffFloor q
  have hδ : 0 < δ := mul_pos (by norm_num) (cutoffFloor_pos s.exponent)
  have h₀ : δ ≤ k := (mul_le_mul_of_nonneg_left (cutoffFloor_le s h.profile)
    (by norm_num : 0 ≤ (3:ℝ)/4)).trans hk
  have h₁ := hm.bounds s h.profile (hδ.trans_le h₀) le_rfl ha hx
  have h₂ : ‖y‖ ^ 2 ≤ 4 * d q / floorK q R δ := by
    rw [le_div_iff₀ (floorK_pos s hδ),floorK]
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le h₀ 2)
      (mul_nonneg (oddLow_pos s.exponent s.Rpos).le (sq_nonneg ‖y‖))
    linarith only [hh,h₁.2.2.2.1]
  refine (h.scalarWave_mass s.thin (parity_memLp s h.profile x y)).trans
    ((parity_mass s h.profile x y).trans ?_)
  unfold highMass
  dsimp only [δ] at h₂
  linarith only [h₁.1,h₂]

end GsqgSingular.Band
