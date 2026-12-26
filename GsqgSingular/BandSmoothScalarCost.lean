/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothForced
public import GsqgSingular.BandSmoothZero

@[expose] public section

/-! # Uniform L² bound of the signed scalar extension -/

noncomputable section
open Set MeasureTheory Filter Real
open scoped InnerProductSpace
namespace GsqgSingular.Band
open Hyperplane

variable {ε q R k : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℂ}

theorem Bump.scalar_cost (h : Bump ε φ) (hε : ε ≤ 1/10) :
    ∃ A : ℝ, 0 < A ∧ ∀ f : FullGraph (density φ),
      (∫ z, ‖scalarWave φ f z‖) ≤ A*‖f‖ ∧
      ‖(h.scalarWave_memLp hε (Lp.memLp f)).toLp (scalarWave φ f)‖ ≤ A*‖f‖ := by
  have hp := h.probability
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-2:ℝ)) (b := 2)).exists_bound_of_continuousOn
    h.even_smooth.continuous.continuousOn
  let A := max 2 C
  have ha : 2 ≤ A := le_max_left _ _
  have ha₀ := zero_lt_two.trans_le ha
  have hb (z : ℝ) : ‖evenBump φ z‖ ≤ A := by
    by_cases hz : evenBump φ z = 0
    · simpa only [hz,norm_zero] using ha₀.le
    have hr := (abs_lt.mp ((h.even_active hε z).mp hz)).2
    exact (hC z (abs_le.mp (by linarith : |z| ≤ 2))).trans (le_max_right _ _)
  refine ⟨A,ha₀,fun f => ⟨(h.scalarWave_mass hε (Lp.memLp f)).trans
    ((graph_mass f).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))),?_⟩⟩
  let g := (h.scalarWave_memLp hε (Lp.memLp f)).toLp (scalarWave φ f)
  have hi := (h.graph_integrable hε).mp (Lp.memLp f).norm.integrable_sq
  have hj := (Lp.memLp g).norm.integrable_sq
  have hu : ∀ᵐ z, ‖g z‖^2 ≤ A^2 * ((evenBump φ z)^2 • ‖f z‖^2) := by
    filter_upwards [(h.scalarWave_memLp hε (Lp.memLp f)).coeFn_toLp] with z hz
    rw [show g z = scalarWave φ f z from hz,h.scalarWave_eq hε,norm_mul,norm_smul,
      Real.norm_of_nonneg (sq_nonneg _),smul_eq_mul]
    have ht : ‖(Real.sign z:ℂ)‖ ≤ 1 := by
      rcases Real.sign_apply_eq z with h|h|h <;> simp [h]
    have hl := pow_le_pow_left₀ (norm_nonneg _) (hb z) 2
    rw [Real.norm_eq_abs,sq_abs] at hl
    refine (pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (by positivity) ht) 2).trans ?_
    rw [mul_pow,sq (evenBump φ z ^ 2),mul_assoc]
    exact mul_le_mul_of_nonneg_right hl (by positivity)
  have he := integral_mono_ae hj (hi.const_mul (A^2)) hu
  rw [integral_const_mul,← h.graph_integral hε] at he
  have hn {ν : Measure ℝ} (v : Lp ℂ 2 ν) : (∫ z, ‖v z‖^2 ∂ν) = ‖v‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  rw [hn g,hn f,← mul_pow] at he
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp he

theorem Smooth.potential_rows (hq : q ∈ Ioo (0:ℝ) 1) (hk : 0 ≤ k) (hf : Integrable f) :
    ∀ᵐ z, Integrable (fun u => f u * (Riesz.block q k (z-u):ℂ)) := by
  rcases hk.eq_or_lt with rfl|hk
  · filter_upwards [(potential_integrable hq zero_lt_one hf).2] with z hz
    let F := fun k u => f u * (Riesz.block q k (z-u):ℂ)
    have hm : AEStronglyMeasurable (F 0) := hf.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.measurable.comp ((Riesz.block_measurable hq 0).comp
        (measurable_const.sub measurable_id))).aestronglyMeasurable
    have h₁ : Integrable (F 1) := hz
    have hΔ : Integrable (F 0 - F 1) := by
      refine (hf.norm.mul_const (1^q * L q 1 0)).mono' (hm.sub h₁.aestronglyMeasurable)
        (Eventually.of_forall fun u => ?_)
      rw [Pi.sub_apply]
      dsimp only [F]
      rw [← mul_sub,norm_mul]
      exact mul_le_mul_of_nonneg_left (Smooth.block_difference_zero hq zero_lt_one _)
        (norm_nonneg _)
    simpa only [sub_add_cancel] using hΔ.add h₁
  exact (potential_integrable hq hk hf).2

end GsqgSingular.Band
