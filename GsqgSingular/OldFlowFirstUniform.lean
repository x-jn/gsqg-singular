/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowFirstShift
public import GsqgSingular.OldFlowFirstCost

@[expose] public section

/-!
# Uniform first-strip comparison on the entire horizontal lift

The lift is recentered at the horizontal coordinate of the evaluation
point. The phase in the resulting first wave is unchanged when the
translation is undone.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real MovingFrame FirstProfile GraphLevel FirstStretch
open GraphKernel (firstWave)
open OldField (Uniform safe scaled strip_shear)
set_option maxRecDepth 4096

variable {α e k D K l r μ N : ℝ} {φ : ℝ → ℝ}

theorem WaveDefect.of_shift {x a : Point} {Y g : Field} {V : Point → Point}
    (h : WaveDefect α l μ r N (centreShift a g) (centreShift a Y) (centreShift a V) x) :
    WaveDefect α l μ r N g Y V (x+a) := by
  unfold WaveDefect Defect at h
  simp only [centreShift_safe,centreShift_fderiv] at h
  exact h

set_option maxHeartbeats 650000 in
theorem first_uniform (ha : 1 < α) (hu : α < 2) (hp : Band.Bump e φ)
    (he : e ≤ 1/10) (hk : 0 ≤ k) (hK : 0 ≤ K) (hD : 0 ≤ D) (fmax : ℝ) :
    ∃ N : ℝ, 0 ≤ N ∧
    ∀ {δ P κ f l t : ℝ} {u : ℝ → ℂ} {F : Path} (hP : 0 < P),
      1 ≤ l → 4*δ*l^6 ≤ 1 → δ^(α-1) ≤ K*(l⁻¹)^400 →
      0 < f → f ≤ fmax → δ*P = 2*π →
      Perturbation δ f l D (flat hP δ (signedDensity φ))
        (leading hP κ δ (signedDensity φ) (firstWave u)) F →
      Uniform k (harmonic κ (signedDensity φ) u) → t ∈ full l → (∀ x, |F t x| ≤ 1) →
      ∀ x : Point, |x.2| ≤ 1/4 →
      WaveDefect α l 1 (waveAt l f t) N (OldField.strip φ) (harmonic κ (signedDensity φ) u)
        (scaled δ (1,0) 0 (δ^α • Synthesis.velocity α (F t))) x := by
  obtain ⟨B,C,A,hB,hC,hA,hlin⟩ := first_linearization ha hu
  have hN : 0 ≤ 2*D*exp fmax := by positivity
  refine ⟨_,firstCost.nonneg hB.le hC.le hA.le hk hK hN,?_⟩
  intro δ P κ f l t u F hP hl hr hδ' hf hf' hπ hpert hY ht hb x hx
  have hδ := hpert.pos
  have hl' := zero_lt_one.trans_le hl
  have hw : 4 ≤ δ⁻¹ := by
    rw [← one_div,le_div_iff₀ hδ]
    exact (le_mul_of_one_le_right (by positivity : 0 ≤ 4*δ)
      (one_le_pow₀ hl (n := 6))).trans hr
  let a : Point := (x.1,0)
  let y : Point := (0,x.2)
  obtain ⟨hprof,hscalar⟩ := first_shifted hpert hp he hπ hw
    (pow_pos (inv_pos.mpr hl') 400) ht hb x.1
  obtain ⟨h₀,h₁,h₂,h₃⟩ := first_noise hl hf hf' ht hD
  have hunit : dot ((1,0):Point) (1,0) = 1 := by norm_num [dot]
  have htail : 0*(1:ℝ)^(-α)*l^6 ≤ (l⁻¹)^400 := by
    rw [zero_mul,zero_mul]
    positivity
  have hfit : |y.1| ≤ l^6 := by
    change |(0:ℝ)| ≤ l^6
    rw [abs_zero]
    positivity
  have hj := hlin hl zero_lt_one zero_lt_one (le_refl (0:ℝ)) hunit
    (G := (0:Field)) measurable_const (fun _ => by simp) (fun _ => rfl)
    hr htail hprof hδ' hK hN (strip_shear hp he).toUniform (centreShift_uniform hY a)
    h₀ h₁ h₂ h₃ hscalar hfit hx
  dsimp only at hj
  rw [zero_exterior,add_zero,centreShift_scaled ha hu (hpert.regular t ht) δ a,
    ← centreShift_strip φ x.1] at hj
  have heq : y+a = x := by ext <;> simp [y,a]
  have hfull := WaveDefect.of_shift (a := a) hj
  rw [heq] at hfull
  exact hfull

end GsqgSingular.OldFlow
end
