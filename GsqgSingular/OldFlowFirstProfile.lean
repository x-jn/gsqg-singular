/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldHarmonic
public import GsqgSingular.OldFieldDefect
public import GsqgSingular.FirstProfileAssembly
public import GsqgSingular.RecoveryEnergyFirst

@[expose] public section

/-!
# The first row in Euclidean strip coordinates

The torus lift is sampled on the box of radius δ⁻¹, strictly below the
periodic seam. The scalar discrepancy in the plateau comparison is zero.
Only the Taylor remainder in the harmonic comparison survives.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real MovingFrame FirstProfile GraphLevel FirstStretch
open GraphKernel (firstWave)
open OldField (Profile Plateau leading_match zero_column)
set_option maxRecDepth 4096

variable {δ P e D f κ t l ε : ℝ} {hP : 0 < P} {φ : ℝ → ℝ} {u : ℝ → ℂ} {F : Path}
    {z : Point}

theorem flat_match (hδ : 0 < δ) (hp : Band.Bump e φ) (he : e ≤ 1/10)
    (hz : ‖z‖ ≤ P/4) :
    flat hP δ (signedDensity φ) (δ • z) = OldField.strip φ z := by
  have hc : GraphLevel.center hP z.2 = z.2 := by
    by_contra hn
    have h := (GraphLevel.center_gap hP hn).trans (abs_sub _ _)
    have hy : |z.2| ≤ P/4 := (norm_snd_le z).trans hz
    linarith only [hP,h,hy,GraphLevel.abs_center hP z.2]
  simp only [flat,Prod.smul_snd,smul_eq_mul,inv_mul_cancel_left₀ hδ.ne',hc,
    zero_column hp he,OldField.strip]

def rescale (δ : ℝ) (F : Field) := F ∘ ⇑(δ • rotation (1,0) : Mat)

theorem rescale_apply (δ : ℝ) (F : Field) (z : Point) :
    rescale δ F z = F (δ • z) := by
  simp [rescale,rotation_apply]

theorem strip_length (hδ : 0 < δ) (hπ : δ*P = 2*π) : δ⁻¹ ≤ P/4 := by
  apply (inv_le_iff_one_le_mul₀ hδ).mpr
  rw [mul_comm,← mul_div_assoc,hπ]
  linarith only [Real.pi_gt_three]


theorem first_profile (h : Perturbation δ f l D (flat hP δ (signedDensity φ))
      (leading hP κ δ (signedDensity φ) (firstWave u)) F)
    (hp : Band.Bump e φ) (he : e ≤ 1/10) (hπ : δ*P = 2*π)
    (hl : 4 ≤ δ⁻¹) (hε : 0 < ε) (ht : t ∈ full l) (hb : ∀ x, |F t x| ≤ 1) :
    Profile δ δ⁻¹ ε (1,0) (F t) (rescale δ (F t)) ∧
    ∀ z ∈ Metric.closedBall (0:Point) δ⁻¹,
      |rescale δ (F t) z - OldField.strip φ z -
        waveAt l f t * harmonic κ (signedDensity φ) u z| ≤
        D * (noise l + FirstStretch.freq l ^ 2) := by
  have hδ := h.pos
  have hs := strip_length hδ hπ
  have hflat : OldField.Plateau δ⁻¹ (rescale δ (F t)) := by
    intro z hx hy
    have hz : ‖z‖ ≤ δ⁻¹ := by
      rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
      exact max_le hx (by linarith only [hy,hl])
    have hy' : |(δ • z).2| ≤ 17/20*δ := by
      rw [Prod.smul_snd,smul_eq_mul,abs_mul,abs_of_pos hδ]
      linarith only [hδ,mul_le_mul_of_nonneg_left hy hδ.le]
    rw [rescale_apply,h.constant _ ht _ hy',flat_match hδ hp he (hz.trans hs)]
    exact hp.plateau he (by linarith only [he,hy])
  refine ⟨⟨hδ,hl,hε,by norm_num [dot],h.regular _ ht,hb,
    ((h.regular _ ht).1.continuous.comp (δ • rotation (1,0)).continuous).measurable,
    fun x => hb _,hflat,hflat,?_⟩,?_⟩
  · simpa [rescale] using (sq_nonneg ε)
  · intro z hz
    have hz' := (mem_closedBall_zero_iff.mp hz).trans hs
    rw [rescale_apply,← flat_match (hP := hP) hδ hp he hz',
      ← leading_match hP hδ κ (signedDensity φ) u z hz']
    exact h.taylor _ ht _

set_option maxHeartbeats 500000 in
theorem first_noise {fmax : ℝ}
    (hl : 1 ≤ l) (hf : 0 < f) (hf' : f ≤ fmax) (ht : t ∈ full l) (hd : 0 ≤ D) :
    0 ≤ waveAt l f t ∧ waveAt l f t ≤ 1 ∧
    0 ≤ D*(noise l + FirstStretch.freq l ^ 2) ∧
    D*(noise l + FirstStretch.freq l ^ 2) ≤
      (2*D*exp fmax)*((l⁻¹)^30 * waveAt l f t) := by
  have hpos := zero_lt_one.trans_le hl
  have hi := (inv_pos.mpr hpos).le
  have hu := inv_le_one_of_one_le₀ hl
  obtain ⟨h₀,h₁⟩ := wave_range hpos hf hf' ht
  obtain ⟨hn,_,hn'⟩ := noise_bounds hl
  have hw := (mul_pos (exp_pos _) (FirstProfile.freq_pos hpos)).le.trans h₀
  have hx : FirstStretch.freq l ≤ exp fmax * waveAt l f t := by
    rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)] at h₀
    exact h₀
  have hy : noise l ≤ (l⁻¹)^30 * (exp fmax * waveAt l f t) :=
    mul_le_mul (pow_le_pow_of_le_one hi hu (by decide : 30 ≤ 75)) hx
      (FirstProfile.freq_pos hpos).le (pow_nonneg hi _)
  exact ⟨hw,h₁.trans (pow_le_one₀ hi hu),mul_nonneg hd (add_nonneg hn.le (sq_nonneg _)),
    (mul_le_mul_of_nonneg_left (add_le_add hy (hn'.trans hy)) hd).trans_eq (by ring)⟩

end GsqgSingular.OldFlow
end
