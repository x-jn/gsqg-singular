/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothWeight

@[expose] public section

/-!
# Passing through zero frequency after localization

The unmodulated potential itself need not be integrable on the line.
Its difference from the modulated potential is bounded in essential
supremum by a constant times the frequency to the power q. This yields
a uniform limit of the Fourier transforms of localized potentials.
-/

noncomputable section
open Set MeasureTheory Filter Real
open scoped FourierTransform Topology
namespace GsqgSingular.Band.Smooth

variable {q k r C : ℝ} {f m : ℝ → ℂ}

theorem block_difference_zero (hq : q ∈ Ioo (0:ℝ) 1) (hk : 0 < k) (x : ℝ) :
    ‖(Riesz.block q 0 x : ℂ) - (Riesz.block q k x : ℂ)‖ ≤ k^q * L q 1 0 := by
  have hr := L_pos hq zero_lt_one 0
  rw [← Complex.ofReal_sub,Complex.norm_real,Riesz.block,Riesz.block,abs_zero,abs_of_pos hk]
  by_cases hx : |x| = 0
  · simpa [G,hx] using (show 0 ≤ k^q * L q 1 0 by positivity)
  rw [G,G,ite_eq_right hx,ite_eq_right hx,L_zero,sub_zero,sub_sub_cancel,
    Real.norm_of_nonneg (L_nonneg hq _ _),← L_at_zero hq hk.le]
  exact L_anti hq k le_rfl (abs_nonneg _)

theorem potential_measurable (hq : q ∈ Ioo (0:ℝ) 1) (hf : Integrable f) (k : ℝ) :
    AEStronglyMeasurable (potential q k f) := by
  have hm : Measurable (fun w : ℝ × ℝ => (Riesz.block q k (w.1-w.2) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      ((Riesz.block_measurable hq k).comp (measurable_fst.sub measurable_snd))
  exact (hf.aestronglyMeasurable.comp_snd.mul hm.aestronglyMeasurable).integral_prod_right'

theorem potential_difference_zero (hq : q ∈ Ioo (0:ℝ) 1) (hf : Integrable f)
    (hk : 0 < k) :
    ∀ᵐ z, ‖potential q 0 f z - potential q k f z‖ ≤
      (∫ u, ‖f u‖) * (k^q * L q 1 0) := by
  filter_upwards [(potential_integrable hq hk hf).2] with z hz
  let F := fun k u => f u * (Riesz.block q k (z-u):ℂ)
  let A := k^q * L q 1 0
  have hd : ∀ᵐ u, ‖F 0 u - F k u‖ ≤ ‖f u‖ * A := by
    refine Eventually.of_forall fun u => ?_
    dsimp only [F]
    rw [← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_left (block_difference_zero hq hk _) (norm_nonneg _)
  have hm : AEStronglyMeasurable (F 0) := hf.aestronglyMeasurable.mul
    (Complex.continuous_ofReal.measurable.comp ((Riesz.block_measurable hq 0).comp
      (measurable_const.sub measurable_id))).aestronglyMeasurable
  have hΔ : Integrable (F 0 - F k) :=
    (hf.norm.mul_const A).mono' (hm.sub hz.aestronglyMeasurable) hd
  have h₀ : Integrable (F 0) := by
    have h₁ : Integrable (F k) := hz
    simpa only [sub_add_cancel] using hΔ.add h₁
  change ‖(∫ u, F 0 u) - ∫ u, F k u‖ ≤ _
  rw [← integral_sub h₀ hz,← integral_mul_const]
  exact norm_integral_le_of_norm_le (hf.norm.mul_const A) hd

theorem localized_difference (hq : q ∈ Ioo (0:ℝ) 1) (hf : Integrable f)
    (hm : Integrable m) (hk : 0 < k) :
    Integrable (fun z => m z * potential q 0 f z - m z * potential q k f z) ∧
    (∫ z, ‖m z * potential q 0 f z - m z * potential q k f z‖) ≤
      (∫ z, ‖m z‖) * ((∫ u, ‖f u‖) * (k^q * L q 1 0)) := by
  let A := (∫ u, ‖f u‖) * (k^q * L q 1 0)
  let F := fun k z => m z * potential q k f z
  have hF (k : ℝ) : AEStronglyMeasurable (F k) :=
    hm.aestronglyMeasurable.mul (potential_measurable hq hf k)
  have hd : ∀ᵐ z, ‖F 0 z - F k z‖ ≤ ‖m z‖ * A := by
    filter_upwards [potential_difference_zero hq hf hk] with z hz
    dsimp only [F]
    rw [← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
  have hi : Integrable (F 0 - F k) :=
    (hm.norm.mul_const A).mono' ((hF 0).sub (hF k)) hd
  rw [← integral_mul_const]
  exact ⟨hi,integral_mono_ae hi.norm (hm.norm.mul_const A) hd⟩

theorem localized_integrable (hq : q ∈ Ioo (0:ℝ) 1) (hf : Integrable f)
    (hm : Integrable m) (hi : ∀ k > 0, Integrable (fun z => m z * potential q k f z))
    (hk : 0 ≤ k) : Integrable (fun z => m z * potential q k f z) := by
  obtain rfl|hk := hk.eq_or_lt
  · let F := fun k z => m z * potential q k f z
    have hd : Integrable (F 0 - F 1) := (localized_difference hq hf hm zero_lt_one).1
    have h₁ : Integrable (F 1) := hi _ zero_lt_one
    simpa only [sub_add_cancel] using hd.add h₁
  exact hi k hk

theorem localized_transfer (hq : q ∈ Ioo (0:ℝ) 1) (hf : Integrable f) (hm : Integrable m)
    (hi : ∀ k > 0, Integrable (fun z => m z * potential q k f z)) (r ξ : ℝ)
    (hb : ∀ k > 0, W r ξ * ‖𝓕 (fun z => m z * potential q k f z) ξ‖ ≤ C) (hk : 0 ≤ k) :
    W r ξ * ‖𝓕 (fun z => m z * potential q k f z) ξ‖ ≤ C := by
  obtain rfl|hk := hk.eq_or_lt
  swap
  · exact hb k hk
  let F := fun k z => m z * potential q k f z
  let E := fun k : ℝ => (∫ z, ‖m z‖) * ((∫ u, ‖f u‖) * (k^q * L q 1 0))
  have h₀ : Integrable (F 0) := localized_integrable hq hf hm hi le_rfl
  have hc : Continuous E := by
    unfold E
    have ht := hq.1
    fun_prop
  have hl : Tendsto (fun k => W r ξ * E k + C) (𝓝[>] (0:ℝ)) (𝓝 C) := by
    have he := ((hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto.const_mul
      (W r ξ)).add_const C
    simpa [E,zero_rpow hq.1.ne'] using he
  refine ge_of_tendsto hl ?_
  filter_upwards [self_mem_nhdsWithin] with k hk'
  have hk : 0 < k := hk'
  have h₁ : 𝓕 (F 0) ξ - 𝓕 (F k) ξ = 𝓕 (F 0 - F k) ξ := by
    rw [fourier_phase,fourier_phase,fourier_phase,← integral_sub
      (transform_integrable h₀ _) (transform_integrable (hi k hk) _)]
    simp only [Pi.sub_apply,mul_sub,F]
  have h₂ : ‖𝓕 (F 0) ξ - 𝓕 (F k) ξ‖ ≤ E k := by
    rw [h₁]
    exact (Real.norm_fourier_le_integral_norm _ _).trans (localized_difference hq hf hm hk).2
  rw [← sub_add_cancel (𝓕 (F 0) ξ) (𝓕 (F k) ξ)]
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (W_pos _ _).le).trans
    (by rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_left h₂ (W_pos _ _).le) (hb k hk))

end GsqgSingular.Band.Smooth
