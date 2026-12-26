/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldWaveSign
public import GsqgSingular.GraphKernelLinear

@[expose] public section

/-!
# Identification of the horizontal Fourier coefficient

Taking expanding periods identifies the plane coefficient computed from
the physical gradient with the vertical Green function integral.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Real
namespace GsqgSingular.OldField
open GraphLevel FirstProfile
open GraphKernel (firstWave)

variable {α P δ e f μ B : ℝ} {p φ : ℝ → ℝ} {u : ℝ → ℂ}
  {I : Set ℝ} {Z : Event → ℝ}

def weight (α f : ℝ) (p : ℝ → ℝ) (u : ℝ → ℂ) (y : ℝ) :=
  p y * Band.G (α-1) f |y| * (u y).re

theorem complex_integrable (ha : 1 < α) (hu : α < 2)
    (A : Admissible e I p Z) (h : Band.SmoothWave e φ (α-1) f μ u)
    (hb : ∀ y, |p y| ≤ B) :
    Integrable (GraphKernel.blockDensity α f 0 (fun y => (p y : ℂ) * u y)) := by
  let v := fun y : ℝ => (p y : ℂ) * u y
  have hv : Measurable v :=
    (Complex.continuous_ofReal.comp A.density).measurable.mul h.smooth.continuous.measurable
  have hv' (y) : ‖v y‖ ≤ B := by
    have hB := (abs_nonneg _).trans (hb y)
    by_cases hy : p y = 0
    · simpa [v,hy] using hB
    have hy' : y ∈ Horizontal.VerticalJet.domain e := (supported A hy).elim Or.inr Or.inl
    unfold v
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (h.upper y hy')).trans (hb y)
  have hs (y : ℝ) (hy : v y ≠ 0) : |0-y| ≤ 3 := by
    have hy' : p y ≠ 0 := fun he => hy (by simp [v,he])
    rw [zero_sub,abs_neg]
    linarith only [(band_distance A.narrow (supported A hy')).2]
  exact (GraphKernel.source_transform ha hu f hv hv' hs).1

theorem weight_eq (hf : 0 < f) (α : ℝ) (p : ℝ → ℝ) (u : ℝ → ℂ) :
    weight α f p u = fun y =>
      (GraphKernel.blockDensity α f 0 (fun w => (p w : ℂ) * u w) y).re := by
  funext y
  rw [weight,GraphKernel.blockDensity,Complex.re_ofReal_mul,abs_of_pos hf,zero_sub,abs_neg,
    Complex.re_ofReal_mul]
  ring

theorem weight_integrable (ha : 1 < α) (hu : α < 2) (hf : 0 < f)
    (A : Admissible e I p Z) (h : Band.SmoothWave e φ (α-1) f μ u)
    (hb : ∀ y, |p y| ≤ B) : Integrable (weight α f p u) := by
  rw [weight_eq hf]
  exact (complex_integrable ha hu A h hb).re

theorem periodic_weight_cost (ha : 1 < α) (hu : α < 2) (hf : 0 < f)
    (hδ : 0 < δ) (hd : δ ≤ 1) (hs : δ*P = 2*π)
    (A : Admissible e I p Z) (hn : Normalized e p)
    (h : Band.SmoothWave e φ (α-1) f μ u)
    (hi : Integrable (modeDensity α P δ f p u 0)) (hw : Integrable (weight α f p u)) :
    |2*f^2 * (∫ y, modeDensity α P δ f p u 0 y) - 2*f^2 * (∫ y, weight α f p u y)| ≤
      δ^(α-1) * (4*f^2*Riesz.modeConstant α) := by
  let R := δ^(α-1) * Riesz.modeConstant α
  have he (y : ℝ) : |modeDensity α P δ f p u 0 y - weight α f p u y| ≤ |p y| * R := by
    by_cases hy : p y = 0
    · simp [modeDensity,weight,hy]
    have hy' := supported A hy
    have hy'' : y ∈ Horizontal.VerticalJet.domain e := hy'.elim Or.inr Or.inl
    obtain ⟨hv,hne⟩ := vertical_range hδ hd A.narrow (Y := 0) (by norm_num) hy'
    let E := Riesz.modeError α δ f (0-y)
    have hE : ‖E‖ ≤ R := by
      simpa [E,R] using Riesz.modeError_bound_delta ha hu hδ f hv 0
    have hh : modeDensity α P δ f p u 0 y - weight α f p u y = p y * (E * u y).re := by
      rw [modeDensity,weight,Riesz.periodicMode_eq ha hu hδ hs f hv hne,add_mul,Complex.add_re,
        Complex.re_ofReal_mul,abs_of_pos hf]
      unfold E
      rw [zero_sub,abs_neg]
      ring
    rw [hh,abs_mul]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
      ((norm_mul E (u y)).trans_le
        ((mul_le_of_le_one_right (norm_nonneg _) (h.upper y hy'')).trans hE))) (abs_nonneg _)
  have hh := integral_mono (hi.sub hw).abs (A.integrable.abs.mul_const R) he
  rw [integral_mul_const,abs_mass A hn] at hh
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*f^2),← integral_sub hi hw]
  exact (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans hh)
    (by positivity : 0 ≤ 2*f^2)).trans_eq (by unfold R; ring)

theorem wave_integral (ha : 1 < α) (hu : α < 2) (hf : 0 < f)
    (A : Admissible e I p Z) (hn : Normalized e p) (hp : ContDiff ℝ ∞ p)
    (h : Band.SmoothWave e φ (α-1) f μ u) (hb : ∀ y, |p y| ≤ B) :
    Integrable (weight α f p u) ∧
      β₁ α (harmonic f p u) = 2*f^2 * ∫ y, weight α f p u y := by
  have hw := weight_integrable ha hu hf A h hb
  have hg := eigen_harmonic A h hb
  obtain ⟨C,_,hC⟩ := central_error ha hu hg.nonneg
  refine ⟨hw,sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm ?_ (abs_nonneg _)))⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  have hε' := half_pos hε
  obtain ⟨N,P,δ,hP,hδ,hd,hs,hN,h₁,h₂⟩ :=
    large_cell ha hf hε' hε' C (4*f^2*Riesz.modeConstant α)
  have hp₀ : 0 < P := by linarith
  have hp₁ : 5/2 < P := by linarith
  have hh := leading_regular hp₀ hp₁ hδ hs A hp h.smooth hN
  have he := hC hP hδ hh (leading_bound hp₀ δ hg.toUniform) hg.toUniform
    (eigen_flat A f u) (leading_match hp₀ hδ f p u)
  have hu' : |waveShear α δ (leading hp₀ f δ p (firstWave u)) -
      β₁ α (harmonic f p u)| ≤ ε/2 := (EarlyStretch.box_of_norm (he.trans h₁)).c
  obtain ⟨hi,heq⟩ := waveShear_formula ha hu hp₀ hp₁ hδ hd hs A hp h.smooth hN
  rw [heq] at hu'
  have hw' := (periodic_weight_cost ha hu hf hδ hd hs A hn h hi hw).trans h₂
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp hu').1,(abs_le.mp hu').2,(abs_le.mp hw').1,
    (abs_le.mp hw').2]

end GsqgSingular.OldField
end
