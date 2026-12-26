/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandGraph
public import GsqgSingular.BandProfile
public import Mathlib.MeasureTheory.Group.Measure

@[expose] public section

/-!
# From the graph space to scalar perturbations

For a smooth two-sided strip the graph measure is exactly the square
of the even bump times Lebesgue measure. Multiplication by the negative
derivative of the strip sends graph displacements to scalar perturbations.
-/

noncomputable section
open Set MeasureTheory Filter
namespace GsqgSingular.Band

variable {ε : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℂ}

theorem density_reflect (φ : ℝ → ℝ) :
    (density φ).map (MeasurableEquiv.neg ℝ) = density (fun z => φ (-z)) := by
  ext A hA
  rw [Measure.map_apply (MeasurableEquiv.neg ℝ).measurable hA,density,density,
    withDensity_apply',withDensity_apply']
  change (∫⁻ z in Neg.neg ⁻¹' A, ENNReal.ofReal (φ z ^ 2)) = _
  have he := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding (fun z => ENNReal.ofReal (φ (-z) ^ 2)) A
  simpa only [neg_neg] using he

theorem Bump.both_density (h : Bump ε φ) (hε : ε ≤ 1/10) :
    both (density φ) = density (evenBump φ) := by
  have hm : Measurable (fun z => ENNReal.ofReal (φ z ^ 2)) :=
    (h.smooth.continuous.pow 2).measurable.ennreal_ofReal
  rw [both,density_reflect,density,density,density,← withDensity_add_left hm]
  refine withDensity_congr_ae (Eventually.of_forall fun z => ?_)
  rcases le_total z 0 with hz | hz
  · simp [evenBump,h.left_zero hε hz]
  simp [evenBump,h.left_zero hε (neg_nonpos.mpr hz)]

theorem Bump.graph_ae (h : Bump ε φ) (hε : ε ≤ 1/10) {P : ℝ → Prop} :
    (∀ᵐ z ∂both (density φ), P z) ↔ ∀ᵐ z, evenBump φ z ≠ 0 → P z := by
  have hm : Measurable (fun z => ENNReal.ofReal (evenBump φ z ^ 2)) :=
    (h.even_smooth.continuous.pow 2).measurable.ennreal_ofReal
  rw [h.both_density hε,density,
    ae_withDensity_iff hm]
  simp only [ne_eq,ENNReal.ofReal_eq_zero,not_le,sq_pos_iff]

theorem Bump.graph_integrable (h : Bump ε φ) (hε : ε ≤ 1/10) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E} :
    Integrable g (both (density φ)) ↔ Integrable (fun z => (evenBump φ z)^2 • g z) := by
  have hm : Measurable (fun z => ENNReal.ofReal (evenBump φ z ^ 2)) :=
    (h.even_smooth.continuous.pow 2).measurable.ennreal_ofReal
  rw [h.both_density hε,density,integrable_withDensity_iff_integrable_smul'
    hm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _)]

theorem Bump.graph_integral (h : Bump ε φ) (hε : ε ≤ 1/10) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (g : ℝ → E) :
    (∫ z, g z ∂both (density φ)) = ∫ z, (evenBump φ z)^2 • g z := by
  have hm : Measurable (fun z => ENNReal.ofReal (evenBump φ z ^ 2)) :=
    (h.even_smooth.continuous.pow 2).measurable.ennreal_ofReal
  rw [h.both_density hε,density,integral_withDensity_eq_integral_toReal_smul
    hm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _)]

def scalarWave (φ : ℝ → ℝ) (f : ℝ → ℂ) (z : ℝ) : ℂ :=
  (-deriv (b φ) z : ℝ) • f z

theorem Bump.scalarWave_eq (h : Bump ε φ) (hε : ε ≤ 1/10) (f : ℝ → ℂ) (z : ℝ) :
    scalarWave φ f z = (Real.sign z : ℂ) * ((evenBump φ z)^2 • f z) := by
  rw [scalarWave,(h.b_sign hε z).deriv]
  simp only [Complex.real_smul]
  push_cast
  ring

theorem Bump.scalarWave_ne_zero (h : Bump ε φ) (hε : ε ≤ 1/10)
    (hf : ¬ f =ᵐ[both (density φ)] 0) : ¬ scalarWave φ f =ᵐ[volume] 0 := by
  intro hw
  apply hf
  apply (h.graph_ae hε).mpr
  filter_upwards [hw] with z hz hne
  rw [h.scalarWave_eq hε] at hz
  have hs : Real.sign z ≠ 0 := by
    rcases lt_trichotomy z 0 with h₀ | h₀ | h₀
    · simp [Real.sign_of_neg h₀]
    · subst z
      simp [evenBump,h.left_zero hε le_rfl] at hne
    simp [Real.sign_of_pos h₀]
  simpa [Complex.real_smul,hs,hne] using hz

end GsqgSingular.Band
